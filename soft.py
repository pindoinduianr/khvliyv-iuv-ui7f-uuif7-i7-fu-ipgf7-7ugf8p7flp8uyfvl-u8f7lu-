#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
orderflow_bot.py — парсер ордерфлоу (footprint + delta/CVD) с мультисирингом бирж
и алертами в Telegram. Один файл, запуск:  python orderflow_bot.py

Требования: Python 3.10+
    pip install websockets polars orjson "aiogram>=3,<4" loguru python-dotenv duckdb

Только публичные потоки Binance / Bybit / OKX, ключи бирж не нужны.

РЕЖИМ ПО УМОЛЧАНИЮ — «топ роста»: бот сам раз в минуту берёт рейтинг монет по росту за 24 ч
(публичные REST-тикеры бирж), подписывается на сделки только топ-20 (+запас 5 позиций от «мерцания»)
и шлёт алерты только по ним. Список меняется на лету. universe_mode='static' — фиксированный список.
Секреты (опционально) — в файле .env рядом со скриптом:
    TELEGRAM_BOT_TOKEN=...
    TELEGRAM_CHAT_ID=...     (узнать свой chat_id можно командой /id у бота)

Особенности, которые важно знать:
  * Binance — спот (aggTrade), Bybit — linear perpetual, OKX — USDT swap.
    Объём OKX приходит в контрактах, поэтому пересчитывается в базовый актив
    через ctVal (берётся из публичного REST OKX, при ошибке — из запасной таблицы).
  * Свечи строятся по времени сделки от биржи (event time), а не по времени получения.
  * CVD считается с момента запуска скрипта (отдельно по каждой серии).
  * Детекторам нужен «прогрев»: история в M свечей (по умолчанию 30) для сигмы дельты
    и экстремумов CVD, 10 свечей для дивергенции.
  * Серия "ALL" — агрегат по всем биржам для символа (включается aggregate_all).
"""
from __future__ import annotations

import asyncio
import contextlib
import dataclasses
import hashlib
import hmac
import html
import itertools
import math
import os
import random
import re
import signal
import socket
import sys
import threading
import time
from abc import ABC, abstractmethod
from collections import defaultdict, deque
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from decimal import ROUND_DOWN, ROUND_HALF_UP, Decimal
from pathlib import Path
from typing import Any, Optional


def _preflight() -> None:
    """Проверка окружения ДО импорта сторонних библиотек: понятное сообщение вместо голого Traceback."""
    import importlib.util
    from importlib import metadata

    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass

    problems: list[str] = []
    if sys.version_info < (3, 10):
        problems.append(f"Нужен Python 3.10 или новее, сейчас {sys.version.split()[0]}.")

    def has(mod: str) -> bool:
        if mod in sys.modules:
            return True
        try:
            return importlib.util.find_spec(mod) is not None
        except (ImportError, ValueError):
            return False

    pip_names = {
        "websockets": "websockets", "polars": "polars", "orjson": "orjson", "aiogram": "aiogram>=3.7,<4",
        "loguru": "loguru", "dotenv": "python-dotenv", "duckdb": "duckdb", "aiohttp": "aiohttp",
    }
    missing = [pip for mod, pip in pip_names.items() if not has(mod)]
    if missing:
        problems.append("Не установлены пакеты: " + ", ".join(missing))
    try:
        ver = metadata.version("aiogram")
        major, minor = (int(x) for x in ver.split(".")[:2])
        if (major, minor) < (3, 7) or major >= 4:
            problems.append(f"Установлен aiogram {ver}, нужен 3.7+ (но не 4.x).")
            missing.append("aiogram>=3.7,<4")
    except Exception:
        pass  # пакет не найден или нестандартная версия — это отловит проверка выше / импорт

    if problems:
        print("=== Не удалось запустить orderflow_bot.py ===")
        for p in problems:
            print(" - " + p)
        if missing:
            print("\nУстановите командой:\n  python -m pip install -U " + " ".join(f'"{m}"' for m in missing))
        if sys.stdin and sys.stdin.isatty():
            try:
                input("\nНажмите Enter для выхода...")
            except Exception:
                pass
        sys.exit(1)


_preflight()

import aiohttp  # ставится вместе с aiogram; нужен для REST-запроса ctVal к OKX
import duckdb
import orjson
import polars as pl
import websockets
from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramRetryAfter
from aiogram.filters import Command, CommandObject
from aiogram.types import BotCommand, CallbackQuery, InlineKeyboardButton, InlineKeyboardMarkup, Message
from dotenv import load_dotenv
from loguru import logger

load_dotenv()

# =============================================================================
# 1. КОНФИГ И МАППИНГ СИМВОЛОВ
# =============================================================================

# Токен бота зашит по просьбе владельца как запасной вариант.
# Если в .env задан TELEGRAM_BOT_TOKEN — он имеет приоритет.
# ВАЖНО: перед публикацией кода / отправкой его кому-либо замените токен
# (или выпустите новый через @BotFather -> /revoke).
EMBEDDED_TELEGRAM_TOKEN = "8601112236:AAEtfkKD7ebXkFpsxjvpFBIc1JN_EsAu9Po"

# Единый формат символа: BTCUSDT. Тикеры на каждой бирже:
SYMBOL_MAP: dict[str, dict[str, str]] = {
    "BTCUSDT": {"binance": "btcusdt", "bybit": "BTCUSDT", "okx": "BTC-USDT-SWAP"},
    "ETHUSDT": {"binance": "ethusdt", "bybit": "ETHUSDT", "okx": "ETH-USDT-SWAP"},
}

# Запасные значения размера контракта OKX (базовый актив на 1 контракт),
# используются только если REST-запрос к OKX не удался.
OKX_CT_VAL_FALLBACK: dict[str, float] = {
    "BTC-USDT-SWAP": 0.01,
    "ETH-USDT-SWAP": 0.1,
}

SUPPORTED_EXCHANGES = ("binance", "bybit", "okx")


def exchange_symbol(exchange: str, symbol: str) -> str:
    """Единый символ -> тикер конкретной биржи."""
    mapped = SYMBOL_MAP.get(symbol, {}).get(exchange)
    if mapped:
        return mapped
    if exchange == "binance":
        return symbol.lower()
    if exchange == "bybit":
        return symbol
    if exchange == "okx" and symbol.endswith("USDT"):
        return f"{symbol[:-4]}-USDT-SWAP"
    raise ValueError(f"Нет маппинга символа {symbol} для биржи {exchange}")


def _parse_chat_id(raw: Optional[str]) -> Optional[int]:
    if not raw:
        return None
    try:
        return int(raw.strip())
    except ValueError:
        return None


def nice_step(raw: float) -> float:
    """Округляет до «красивого» шага 1 / 2 / 5 × 10^k (для ценового шага кластера)."""
    if not (raw > 0) or not math.isfinite(raw):
        raise ValueError("шаг должен быть положительным числом")
    exp = math.floor(math.log10(raw))
    mant = raw / 10 ** exp
    nice = 1 if mant < 1.5 else 2 if mant < 3.5 else 5 if mant < 7.5 else 10
    return float(f"{nice * 10 ** exp:.12g}")


# Стейблы и фиатные пары не интересны для рейтинга роста.
DEFAULT_EXCLUDE_BASES = frozenset({
    "USDT", "USDC", "BUSD", "TUSD", "FDUSD", "USDP", "DAI", "USDD", "USDE", "USD1", "PYUSD",
    "AEUR", "EURI", "EUR", "GBP", "TRY", "BRL", "XUSD", "RLUSD",
})


@dataclass
class Settings:
    # --- какие монеты ---
    # "gainers" — только топ роста за 24 ч (список обновляется сам); "static" — фиксированный список symbols
    universe_mode: str = "gainers"
    symbols: list[str] = field(default_factory=lambda: ["BTCUSDT", "ETHUSDT"])  # используется в режиме static
    exchanges: list[str] = field(default_factory=lambda: list(SUPPORTED_EXCHANGES))
    # таймфреймы: имя -> длительность в мс
    timeframes: dict[str, int] = field(default_factory=lambda: {"5m": 300_000, "15m": 900_000})
    aggregate_all: bool = True  # дополнительная серия "ALL" (агрегат бирж)

    # --- топ роста ---
    top_n: int = 15                        # алерты — только по монетам из топ-N
    exit_buffer: int = 3                   # данные копим, пока монета в топ-(N+буфер): нет «мерцания» на границе
    min_quote_volume_usd: float = 10_000_000.0   # отсекаем неликвид: оборот за 24 ч, USDT
    rank_refresh_seconds: float = 60.0
    min_dwell_seconds: float = 300.0       # монета, вошедшая в набор, остаётся в нём не меньше N секунд (нет «мерцания»)
    rank_sources: list[str] = field(default_factory=lambda: list(SUPPORTED_EXCHANGES))  # откуда брать рейтинг (по порядку)
    exclude_bases: set[str] = field(default_factory=lambda: set(DEFAULT_EXCLUDE_BASES))
    coinalyze_key: str = field(default_factory=lambda: os.getenv("COINALYZE_API_KEY") or "8f4dc146-46d0-4f12-b937-18851c4db98f")  # ключ coinalyze.net (env COINALYZE_API_KEY важнее)
    instance_port: int = 47831             # служебный порт защиты от двойного запуска (только localhost)
    binance_liq: bool = True               # ликвидации всего рынка Binance (!forceOrder@arr) — добавляются к ликвидациям Bybit
    book_feed: bool = True                 # живой стакан Bybit (orderbook.50 + RPI) по топу роста
    liquidation_feed: bool = True          # публичный поток ликвидаций Bybit (для фильтра позиционирования)
    notify_universe_changes: bool = False  # сообщать в Telegram, когда монета вошла в топ / вышла
    price_guard_ratio: float = 3.0         # сделка с ценой в >N раз от рейтинговой — другой масштаб контракта, игнорируем

    # --- footprint ---
    # ручные шаги кластера (приоритетнее автоматических); для остальных монет шаг считается от цены
    price_step: dict[str, float] = field(default_factory=lambda: {"BTCUSDT": 10.0, "ETHUSDT": 0.5})
    cluster_step_pct: float = 0.0003       # авто-шаг ≈ 0.03% цены, округлённый до 1/2/5·10^k
    candle_grace_ms: int = 2000            # сколько ждать «опоздавших» сделок после границы свечи

    # --- детекторы ---
    absorption_min_usd: float = 30_000.0   # абсорбция: кластер не меньше, $
    absorption_cluster_share: float = 0.25 # …и не меньше этой доли объёма свечи
    absorption_dominance: float = 0.65     # доля агрессивных покупок/продаж в кластере
    absorption_zone_steps: int = 2         # сколько верхних/нижних кластеров свечи считаем «краем»
    stacked_levels: int = 3                # стек дисбалансов: минимум уровней подряд
    stacked_ratio: float = 3.0             # …с перевесом не меньше N раз (диагональное сравнение)
    stacked_min_usd: float = 5_000.0       # …на уровне не меньше, $
    delta_sigma_n: float = 2.5             # N: порог в стандартных отклонениях
    delta_sigma_window_m: int = 12         # M: окно свечей для расчёта сигмы
    divergence_lookback: int = 6           # окно поиска предыдущего хая/лоу
    cvd_extreme_window: int = 12           # окно для экстремумов CVD
    cvd_min_history: int = 4               # минимум свечей до сигналов пересечения нуля CVD
    rvol_window: int = 12                  # окно для среднего объёма свечи (RVOL)
    rvol_boost: float = 3.0                # объём свечи ≥ N× среднего — сигнал сильнее на 1 ступень
    dedup_minutes: float = 5.0             # K: не чаще одного алерта на ситуацию за K минут
    history_len: int = 300                 # свечей истории на серию

    # --- прогрев, фильтры, мониторинг ---
    warmup_candles: int = 60               # сколько последних свечей подтянуть из БД при старте (0 = выкл.)
    warmup_max_gap_minutes: float = 180.0  # если серия простаивала дольше — стартует с нуля
    drop_partial_first_candle: bool = True # первая свеча после старта неполная — не используем
    min_strength: int = 1                  # присылать ситуации силы >= N (1..3), меняется командой /set strength
    use_confidence: bool = False           # False: порог уверенности не используется — решает анализ входа (структура, поток ордеров, позиционирование)
    min_confidence: int = 65               # присылать вердикт, только если уверенность >= N % (/set conf)
    min_evidence_types: int = 2            # сколько РАЗНЫХ типов сигналов должно совпасть (или 1 тип на 2 ТФ и 2 биржах)
    require_confirmation: bool = True      # сигнал уходит только после подтверждения ценой (закрытие свечи за триггером)
    confirm_candles: int = 2               # сколько свечей ждём подтверждения, потом идея отбрасывается
    direction_lock: bool = True            # пока идея по монете в работе, новых сигналов по ней нет (в т.ч. в обратную сторону)
    signal_ttl_minutes: float = 240.0      # максимум жизни идеи, если не было ни стопа, ни цели
    contested_minutes: float = 15.0        # противоречие SHORT/LONG: монета «спорная», молчим столько минут
    stop_atr_mult: float = 1.5             # стоп не ближе N × ATR (средний размах свечи): шум не выбивает
    min_stop_pct: float = 0.006            # …и не ближе 0.6% цены
    tp1_r: float = 1.0                     # цель 1 = N × риск (после неё стоп в безубыток)
    tp2_r: float = 2.2                     # цель 2 = N × риск
    max_chase_atr: float = 1.2             # не входить вдогонку: подтверждающая свеча ушла от триггера дальше N × ATR
    adaptive: bool = True                  # бот учится на своих идеях: типы сигналов, чаще приводящие к стопу, получают меньший вес
    type_mult: dict[str, float] = field(default_factory=dict)  # текущие множители веса типов (считаются автоматически)
    muted_types: set[str] = field(default_factory=set)  # отключённые типы сигналов (/mute)
    feed_stale_seconds: float = 90.0       # поток без сделок дольше этого считается «молчащим»
    feed_alert_after_seconds: float = 60.0 # сообщить в Telegram, если проблема длится дольше
    watchdog_interval: float = 15.0
    startup_message: bool = True           # присылать «Бот запущен» в Telegram

    # --- хранение / циклы ---
    db_path: str = "data/orderflow.duckdb"
    log_file: str = "orderflow_bot.log"
    alert_flush_seconds: float = 2.0
    db_flush_seconds: float = 5.0
    queue_maxsize: int = 200_000

    # --- Telegram ---
    telegram_token: str = field(
        default_factory=lambda: os.getenv("TELEGRAM_BOT_TOKEN") or EMBEDDED_TELEGRAM_TOKEN
    )
    telegram_chat_id: Optional[int] = field(
        default_factory=lambda: _parse_chat_id(os.getenv("TELEGRAM_CHAT_ID"))
    )

    _auto_step: dict[str, float] = field(default_factory=dict, init=False, repr=False)

    def __post_init__(self) -> None:
        self.universe_mode = self.universe_mode.lower()
        if self.universe_mode not in ("gainers", "static"):
            raise ValueError("universe_mode должен быть 'gainers' или 'static'")
        self.symbols = [s.upper() for s in self.symbols]
        self.exchanges = [e.lower() for e in self.exchanges]
        bad = [e for e in self.exchanges if e not in SUPPORTED_EXCHANGES]
        if bad:
            raise ValueError(f"Неподдерживаемые биржи: {bad}")
        if not self.exchanges:
            raise ValueError("Список бирж пуст")
        if not self.timeframes:
            raise ValueError("Список таймфреймов пуст")
        if self.universe_mode == "static":
            if not self.symbols:
                raise ValueError("В режиме static список symbols не должен быть пустым")
            for s in self.symbols:
                for ex in self.exchanges:
                    exchange_symbol(ex, s)  # бросит ValueError, если маппинга нет
        else:
            self.rank_sources = [e.lower() for e in self.rank_sources if e.lower() in SUPPORTED_EXCHANGES]
            if not self.rank_sources:
                raise ValueError("rank_sources: нужна хотя бы одна из бирж binance/bybit/okx")
        if not (1 <= self.top_n <= 100):
            raise ValueError("top_n должен быть от 1 до 100")
        if not (0 <= self.exit_buffer <= 100):
            raise ValueError("exit_buffer должен быть от 0 до 100")
        if self.delta_sigma_window_m < 5:
            raise ValueError("delta_sigma_window_m должен быть >= 5")

    @property
    def exit_rank(self) -> int:
        return self.top_n + self.exit_buffer

    def step_for(self, symbol: str, ref_price: Optional[float] = None) -> float:
        """Шаг ценового кластера: ручной -> уже посчитанный -> считаем от цены (и запоминаем на сессию)."""
        manual = self.price_step.get(symbol)
        if manual:
            return manual
        cached = self._auto_step.get(symbol)
        if cached:
            return cached
        if ref_price and ref_price > 0:
            st = nice_step(ref_price * self.cluster_step_pct)
            self._auto_step[symbol] = st
            return st
        raise KeyError(f"нет шага цены для {symbol}")

    def thresholds_text(self) -> str:
        muted = ", ".join(SIGNAL_TITLES.get(t, t) for t in sorted(self.muted_types)) or "нет"
        lines = [
            "<b>Пороги детекторов</b>",
            f"Дельта-порог: |Δ| &gt; {self.delta_sigma_n}σ за {self.delta_sigma_window_m} свечей",
            f"Дивергенция: окно {self.divergence_lookback} свечей",
            f"CVD: экстремум за {self.cvd_extreme_window} свечей, "
            f"пересечение нуля после {self.cvd_min_history} свечей",
            f"Абсорбция: кластер ≥ ${self.absorption_min_usd:,.0f} и ≥ {self.absorption_cluster_share:.0%} объёма свечи, "
            f"доминирование ≥ {self.absorption_dominance:.0%}, зона {self.absorption_zone_steps} кл. от края",
            f"Стек дисбалансов: ≥ {self.stacked_levels} уровней подряд, перевес ≥ {self.stacked_ratio:g}×",
            f"Дедупликация: {self.dedup_minutes:g} мин",
            f"Подтверждение ценой: " + (f"до {self.confirm_candles} свечей" if self.require_confirmation else "выключено") + f"; блокировка обратного сигнала: {'да' if self.direction_lock else 'нет'}; мин. разных детекторов: {self.min_evidence_types}",
            f"Фильтры: уверенность вердикта ≥ {self.min_confidence}%, сила ситуации ≥ {self.min_strength}; отключены: {muted}",
            f"Таймфреймы: {', '.join(self.timeframes)}",
            f"Биржи: {', '.join(self.exchanges)}",
        ]
        if self.universe_mode == "gainers":
            lines.append(
                f"Монеты: топ-{self.top_n} роста за 24 ч (запас +{self.exit_buffer}), "
                f"мин. оборот ${self.min_quote_volume_usd:,.0f}; рейтинг: {', '.join(self.rank_sources)}"
            )
        else:
            lines.append(f"Символы (фиксированный список): {', '.join(self.symbols)}")
        return "\n".join(lines)


# =============================================================================
# 2. МОДЕЛИ
# =============================================================================

SeriesKey = tuple[str, str, str]  # (exchange | "ALL", symbol, timeframe)

SIG_DIVERGENCE = "DELTA_DIVERGENCE"
SIG_ABSORPTION = "ABSORPTION"
SIG_DELTA_THRESHOLD = "DELTA_THRESHOLD"
SIG_CVD_ZERO = "CVD_ZERO_CROSS"
SIG_CVD_EXTREME = "CVD_EXTREME"
SIG_STACKED = "STACKED_IMBALANCE"

SIGNAL_TITLES = {
    SIG_DIVERGENCE: "Дельта-дивергенция",
    SIG_ABSORPTION: "Абсорбция",
    SIG_DELTA_THRESHOLD: "Пороговая дельта",
    SIG_CVD_ZERO: "CVD пересёк ноль",
    SIG_CVD_EXTREME: "Экстремум CVD",
    SIG_STACKED: "Стек дисбалансов",
}


@dataclass(slots=True)
class Candle:
    exchange: str
    symbol: str
    tf: str
    open_ts: int          # начало свечи, мс
    close_ts: int         # конец свечи, мс
    open: float
    high: float
    low: float
    close: float
    volume: float
    buy_volume: float
    sell_volume: float
    delta: float
    cvd: float            # CVD на закрытии свечи
    poc: float
    buy_sell_ratio: Optional[float]
    trades: int
    step: float
    clusters: list[tuple[float, float, float]]  # (цена, buy, sell)

    @property
    def key(self) -> SeriesKey:
        return (self.exchange, self.symbol, self.tf)


@dataclass(slots=True)
class Signal:
    exchange: str
    symbol: str
    tf: str
    type: str
    direction: str        # "bull" | "bear"
    price: float
    delta: float
    cvd: float
    volume: float
    candle_open_ts: int
    ts: int               # время закрытия свечи, мс
    details: str = ""
    open: float = 0.0     # OHLC сигнальной свечи и ключевой уровень (0 = неизвестно) — для подсказок в алерте
    high: float = 0.0
    low: float = 0.0
    level: float = 0.0
    level2: float = 0.0   # верх диапазона уровней (для стека дисбалансов)
    rvol: float = 0.0     # объём свечи относительно среднего (0 = неизвестно)

    @property
    def uid(self) -> str:
        return f"{self.exchange}|{self.symbol}|{self.tf}|{self.type}|{self.direction}|{self.candle_open_ts}"


@dataclass
class ConnStats:
    connected: bool = False
    trades: int = 0
    parse_errors: int = 0
    dropped: int = 0
    reconnects: int = 0
    last_trade_mono: float = 0.0
    last_error: str = ""


def make_trade(exchange: str, symbol: str, price: float, qty: float, ts_ms: int, side: str) -> Optional[dict]:
    """Единый формат сделки. Некорректные данные -> None."""
    if price <= 0 or qty <= 0 or ts_ms <= 0 or side not in ("buy", "sell"):
        return None
    return {
        "exchange": exchange,
        "symbol": symbol,
        "price": price,
        "qty": qty,
        "timestamp": ts_ms,
        "side": side,  # сторона АГРЕССОРА
    }


# =============================================================================
# 2b. ПАРАМЕТРЫ, МЕНЯЕМЫЕ НА ЛЕТУ (/set, /mute), И ИХ СОХРАНЕНИЕ
# =============================================================================

OVERRIDE_KEY = "overrides"  # ключ в таблице kv

TYPE_ALIASES = {
    "absorption": SIG_ABSORPTION, "abs": SIG_ABSORPTION,
    "divergence": SIG_DIVERGENCE, "div": SIG_DIVERGENCE,
    "delta": SIG_DELTA_THRESHOLD, "threshold": SIG_DELTA_THRESHOLD,
    "cvdzero": SIG_CVD_ZERO, "cvdcross": SIG_CVD_ZERO,
    "cvdextreme": SIG_CVD_EXTREME, "cvdext": SIG_CVD_EXTREME,
    "stacked": SIG_STACKED, "stack": SIG_STACKED, "imbalance": SIG_STACKED, "imb": SIG_STACKED,
}
TYPE_NAMES_HELP = "absorption, divergence, delta, cvdzero, cvdextreme, stacked"


def resolve_signal_type(arg: str) -> Optional[str]:
    """'absorption' / 'cvd_zero' / 'CVD_ZERO_CROSS' -> внутренний тип сигнала (или None)."""
    a = arg.strip().lower().replace("-", "_")
    a2 = a.replace("_", "")
    if a in TYPE_ALIASES:
        return TYPE_ALIASES[a]
    if a2 in TYPE_ALIASES:
        return TYPE_ALIASES[a2]
    for t in SIGNAL_TITLES:
        if t.lower() == a or t.lower().replace("_", "") == a2:
            return t
    return None


def _num(x: str, name: str, lo: float, hi: float) -> float:
    try:
        v = float(str(x).replace(",", "."))
    except ValueError:
        raise ValueError(f"{name}: нужно число, получено «{x}»") from None
    if not (lo <= v <= hi):  # заодно отсекает NaN
        raise ValueError(f"{name}: допустимо от {lo:g} до {hi:g}")
    return v


def set_param(s: Settings, key: str, args: list[str]) -> str:
    """Меняет порог на лету. Возвращает текст подтверждения, при ошибке бросает ValueError с понятным текстом."""
    try:
        return _set_param(s, key.lower(), args)
    except IndexError:
        raise ValueError("не хватает значения") from None


def _set_param(s: Settings, key: str, args: list[str]) -> str:
    if key == "sigma":
        s.delta_sigma_n = _num(args[0], "sigma", 0.5, 10)
        return f"Порог пороговой дельты: {s.delta_sigma_n:g}σ"
    if key == "dedup":
        s.dedup_minutes = _num(args[0], "dedup", 0, 1440)
        return f"Дедупликация: не чаще раза в {s.dedup_minutes:g} мин"
    if key == "dominance":
        v = _num(args[0], "dominance", 0.5, 99)
        if v > 1:  # допускаем проценты: 70 -> 0.70
            v /= 100
        if not (0.5 <= v <= 0.99):
            raise ValueError("dominance: допустимо от 50 до 99 (%)")
        s.absorption_dominance = v
        return f"Доминирование в абсорбции: {v:.0%}"
    if key == "absorb":
        s.absorption_min_usd = _num(args[0], "absorb", 100, 1e9)
        return f"Мин. кластер для абсорбции: ${s.absorption_min_usd:,.0f}"
    if key == "stack":
        s.stacked_levels = int(_num(args[0], "stack", 2, 10))
        return f"Стек дисбалансов: от {s.stacked_levels} уровней подряд"
    if key == "strength":
        v = int(_num(args[0], "strength", 1, 3))
        s.min_strength = v
        return f"Присылаю сигналы силы ≥ {v} ({STRENGTH_LABELS[v]})"
    if key == "confirm":
        v = args[0].lower()
        if v in ("off", "0", "no"):
            s.require_confirmation = False
            return "Подтверждение ценой выключено: сигналы идут сразу (больше ложных)"
        s.require_confirmation = True
        s.confirm_candles = int(_num(v, "confirm", 1, 10))
        return f"Сигнал ждёт подтверждения ценой до {s.confirm_candles} свечей"
    if key == "top":
        s.top_n = int(_num(args[0], "top", 1, 100))
        return f"Топ роста: {s.top_n} монет (запас +{s.exit_buffer}); список обновится в течение минуты"
    if key == "buffer":
        s.exit_buffer = int(_num(args[0], "buffer", 0, 100))
        return f"Запас наблюдения: +{s.exit_buffer} позиций за пределами топ-{s.top_n}"
    if key == "minvol":
        mv = _num(args[0], "minvol", 0, 1e6)  # в миллионах USDT
        s.min_quote_volume_usd = mv * 1e6
        return f"Мин. оборот монеты за 24 ч: ${s.min_quote_volume_usd:,.0f}"
    if key == "conf":
        s.min_confidence = int(_num(args[0], "conf", 10, 95))
        return f"Присылаю вердикты с уверенностью ≥ {s.min_confidence}%"
    if key == "reset":
        ref = Settings(
            telegram_token=s.telegram_token, universe_mode=s.universe_mode, symbols=list(s.symbols),
            exchanges=list(s.exchanges), timeframes=dict(s.timeframes), price_step=dict(s.price_step),
            rank_sources=list(s.rank_sources),
        )
        for name in ("delta_sigma_n", "dedup_minutes", "absorption_dominance", "absorption_min_usd", "stacked_levels",
                     "min_strength", "min_confidence", "min_evidence_types", "confirm_candles", "require_confirmation", "top_n", "exit_buffer", "min_quote_volume_usd"):
            setattr(s, name, getattr(ref, name))
        s.muted_types = set()
        return "Все пороги и фильтры возвращены к значениям по умолчанию"
    raise ValueError(f"неизвестный параметр «{key}»")


def settings_overrides(s: Settings) -> dict:
    return {
        "sigma": s.delta_sigma_n, "dedup": s.dedup_minutes, "dominance": s.absorption_dominance,
        "absorb": s.absorption_min_usd, "stack": s.stacked_levels, "strength": s.min_strength, "conf": s.min_confidence, "confirm": (s.confirm_candles if s.require_confirmation else 0),
        "top": s.top_n, "buffer": s.exit_buffer, "minvol": s.min_quote_volume_usd / 1e6,
        "muted": sorted(s.muted_types), "evidence": s.min_evidence_types, "v": 2, "uconf": s.use_confidence,
    }


def apply_overrides(s: Settings, d: dict) -> int:
    """Применяет сохранённые пользователем пороги (с валидацией). Возвращает число применённых."""
    applied = 0
    if d.get("v") != 2:  # старые сохранённые топ-20/оборот/уверенность заменяются новыми значениями по умолчанию
        d = {k: v for k, v in d.items() if k not in ("top", "buffer", "minvol", "conf")}
    if isinstance(d.get("uconf"), bool):
        s.use_confidence = d["uconf"]
    for key in ("sigma", "dedup", "dominance", "absorb", "stack", "strength", "conf", "confirm", "top", "buffer", "minvol"):
        if key not in d or isinstance(d[key], (dict, list)):  # dict — устаревший формат absorb из прошлых версий
            continue
        try:
            set_param(s, key, [str(d[key])])
            applied += 1
        except ValueError as e:
            logger.warning(f"Сохранённый параметр {key} проигнорирован: {e}")
    if isinstance(d.get("evidence"), int) and 1 <= d["evidence"] <= 3:
        s.min_evidence_types = d["evidence"]
        applied += 1
    if "muted" in d:
        s.muted_types = {t for t in (d.get("muted") or []) if t in SIGNAL_TITLES}
        applied += 1
    return applied


# =============================================================================
# 3. КОННЕКТОРЫ (нативные WebSocket; монеты подписываются и отписываются на лету)
# =============================================================================

def _chunks(seq: list, n: int):
    for i in range(0, len(seq), n):
        yield seq[i:i + n]


class BaseConnector(ABC):
    """Одно WebSocket-соединение на биржу. Набор монет задаётся set_symbols() и применяется без переподключения."""

    name = "base"
    ws_ping_interval: Optional[float] = 20.0   # протокольный ping библиотеки websockets
    heartbeat_payload: Optional[str] = None    # прикладной ping (Bybit/OKX)
    heartbeat_interval: float = 20.0
    recv_timeout: Optional[float] = 60.0       # нет данных дольше -> переподключение (None — полагаемся на ping)

    def __init__(self, queue: asyncio.Queue) -> None:
        self.queue = queue
        self.stats = ConnStats()
        self.label = self.name
        self.desired: set[str] = set()   # что хотим слушать (единый формат символов)
        self.active: set[str] = set()    # на что подписаны на текущем соединении
        self._dirty = asyncio.Event()
        self._fails = 0  # подряд неудачных подключений
        self.rejected: set[str] = set()  # монеты, которых нет на этой бирже (биржа отклонила подписку)
        self._ids = itertools.count(1)

    def set_symbols(self, symbols: Any) -> None:
        new = set(symbols) - self.rejected
        if new != self.desired:
            self.desired = new
            self._on_symbols_changed()
            self._dirty.set()

    def _on_symbols_changed(self) -> None:
        """Подклассы пересобирают карты символов."""

    def _reject(self, symbol: Optional[str], why: str = "") -> None:
        """Биржа сказала, что такого инструмента нет: больше не пытаемся, остальные монеты не страдают."""
        if symbol and symbol not in self.rejected:
            self.rejected.add(symbol)
            self.desired.discard(symbol)
            self.active.discard(symbol)
            logger.info(f"[{self.label}] {symbol}: нет на этой бирже — пропускаю" + (f" ({why})" if why else ""))

    @abstractmethod
    def url(self) -> str: ...

    alt_urls: tuple[str, ...] = ()  # запасные адреса: пробуем по кругу при сбоях подключения

    def current_url(self) -> str:
        urls = (self.url(), *self.alt_urls)
        return urls[self._fails % len(urls)]

    @abstractmethod
    async def subscribe(self, ws: Any, symbols: list[str]) -> Optional[list[str]]:
        """Отправляет подписку. Возвращает список реально подписанных (None — все)."""

    @abstractmethod
    async def unsubscribe(self, ws: Any, symbols: list[str]) -> None: ...

    @abstractmethod
    def parse(self, raw: str | bytes) -> list[dict]: ...

    async def on_open(self, ws: Any) -> None:
        """Подготовка после установления соединения (до чтения сообщений)."""

    async def _apply(self, ws: Any) -> None:
        rem = sorted(self.active - self.desired)
        if rem:
            await self.unsubscribe(ws, rem)
            self.active -= set(rem)
            logger.info(f"[{self.label}] отписка: {', '.join(rem)}")
        add = sorted(self.desired - self.active)
        if add:
            done = await self.subscribe(ws, add)
            done = add if done is None else done
            self.active |= set(done)
            logger.info(f"[{self.label}] подписка: {', '.join(done)}" + (f" (пропущено: {len(add) - len(done)})" if len(done) != len(add) else ""))

    async def _syncer(self, ws: Any) -> None:
        while True:
            await self._dirty.wait()
            self._dirty.clear()
            await self._apply(ws)

    async def _heartbeat(self, ws: Any) -> None:
        while True:
            await asyncio.sleep(self.heartbeat_interval)
            await ws.send(self.heartbeat_payload)

    def _handle_raw(self, raw: str | bytes) -> bool:
        try:
            trades = self.parse(raw)
        except Exception as e:  # битое сообщение не должно ронять соединение
            self.stats.parse_errors += 1
            if self.stats.parse_errors <= 5 or self.stats.parse_errors % 1000 == 0:
                logger.warning(f"[{self.label}] ошибка разбора сообщения ({self.stats.parse_errors}): {e!r}")
            return False
        for t in trades:
            try:
                self.queue.put_nowait(t)
            except asyncio.QueueFull:
                self.stats.dropped += 1
                continue
            self.stats.trades += 1
        if trades:
            self.stats.last_trade_mono = time.monotonic()
        return True

    async def run(self) -> None:
        backoff = 1.0
        while True:
            hb: Optional[asyncio.Task] = None
            syncer: Optional[asyncio.Task] = None
            try:
                logger.info(f"[{self.label}] подключение к {self.current_url()}")
                async with websockets.connect(
                    self.current_url(),
                    ping_interval=self.ws_ping_interval,
                    ping_timeout=45,  # с запасом: кратковременные лаги сети не должны рвать соединение
                    max_size=None,
                    open_timeout=30,
                    family=socket.AF_INET,  # только IPv4: на Windows сломанный IPv6 часто даёт «timed out during opening handshake»
                    close_timeout=5,
                ) as ws:
                    self.stats.connected = True
                    self.active.clear()
                    await self.on_open(ws)
                    if self.heartbeat_payload:
                        hb = asyncio.create_task(self._heartbeat(ws), name=f"hb-{self.label}")
                    syncer = asyncio.create_task(self._syncer(ws), name=f"sync-{self.label}")
                    self._dirty.set()  # применить текущий набор монет к новому соединению
                    got_first = False
                    while True:
                        raw = await asyncio.wait_for(ws.recv(), timeout=self.recv_timeout)
                        if not got_first:
                            got_first = True
                            self._fails = 0
                            backoff = 1.0  # соединение живое — сбрасываем задержку
                            logger.info(f"[{self.label}] данные пошли")
                        self._handle_raw(raw)
            except Exception as e:  # CancelledError сюда не попадает (BaseException)
                self.stats.last_error = repr(e)
                self.stats.reconnects += 1
                self._fails += 1
                delay = backoff * (0.8 + 0.4 * random.random())
                if any(x in repr(e) for x in ("451", "403")):
                    delay = max(delay, 120.0)
                    logger.warning(f"[{self.label}] биржа отклонила подключение ({e!r}) — возможно, она недоступна из вашего региона/IP")
                elif isinstance(e, socket.gaierror) or "getaddrinfo" in repr(e):
                    # у вас пропал интернет / DNS: это не проблема биржи, ждём сеть и подключаемся сами
                    delay = max(delay, 3.0)
                    if self._fails <= 2 or self._fails % 10 == 0:
                        logger.warning(f"[{self.label}] нет связи с сетью/DNS ({type(e).__name__}); повтор через {delay:.0f}с (бот подключится сам, когда интернет вернётся)")
                else:
                    logger.warning(f"[{self.label}] соединение потеряно: {e!r}; переподключение через {delay:.1f}с")
                    if self._fails in (5, 20):
                        logger.warning(f"[{self.label}] {self._fails} неудачных подключений подряд: возможно, биржа блокируется провайдером (нужен VPN) либо нестабильна сеть. Остальные биржи работают независимо")
                await asyncio.sleep(delay)
                backoff = min(backoff * 2, 60.0)
            finally:
                self.stats.connected = False
                self.active.clear()
                for t in (hb, syncer):
                    if t is not None:
                        t.cancel()
                        with contextlib.suppress(asyncio.CancelledError, Exception):
                            await t


class BinanceConnector(BaseConnector):
    """wss://stream.binance.com:9443/ws + динамические SUBSCRIBE/UNSUBSCRIBE на {symbol}@aggTrade."""

    name = "binance"
    recv_timeout = None  # без сделок сообщений может не быть; мёртвое соединение ловит ping/pong библиотеки

    def url(self) -> str:
        return "wss://stream.binance.com:9443/ws"

    async def _send_op(self, ws: Any, method: str, symbols: list[str]) -> None:
        for chunk in _chunks(symbols, 50):
            params = [f"{exchange_symbol('binance', s)}@aggTrade" for s in chunk]
            await ws.send(orjson.dumps({"method": method, "params": params, "id": next(self._ids)}).decode())

    async def subscribe(self, ws: Any, symbols: list[str]) -> Optional[list[str]]:
        await self._send_op(ws, "SUBSCRIBE", symbols)
        return None

    async def unsubscribe(self, ws: Any, symbols: list[str]) -> None:
        await self._send_op(ws, "UNSUBSCRIBE", symbols)

    def parse(self, raw: str | bytes) -> list[dict]:
        m = orjson.loads(raw)
        if not isinstance(m, dict) or m.get("e") != "aggTrade":
            return []
        symbol = m.get("s")
        if symbol not in self.desired:
            return []
        # m == True -> покупатель был мейкером -> агрессор ПРОДАВАЛ
        side = "sell" if m["m"] else "buy"
        t = make_trade("binance", symbol, float(m["p"]), float(m["q"]), int(m["T"]), side)
        return [t] if t else []


class BybitConnector(BaseConnector):
    name = "bybit"
    ws_ping_interval = None
    alt_urls = ("wss://stream.bytick.com/v5/public/linear",)  # зеркало: помогает, если основной домен режется провайдером
    heartbeat_payload = '{"op":"ping"}'

    def __init__(self, queue: asyncio.Queue) -> None:
        super().__init__(queue)
        self.rev: dict[str, str] = {}

    def _on_symbols_changed(self) -> None:
        self.rev = {exchange_symbol("bybit", s): s for s in self.desired}

    def url(self) -> str:
        return "wss://stream.bybit.com/v5/public/linear"

    async def _send_op(self, ws: Any, op: str, symbols: list[str]) -> None:
        for s in symbols:  # по одной монете: отклонённый топик не ломает остальные
            await ws.send(orjson.dumps({"op": op, "args": [f"publicTrade.{exchange_symbol('bybit', s)}"]}).decode())
            await asyncio.sleep(0.03)

    async def subscribe(self, ws: Any, symbols: list[str]) -> Optional[list[str]]:
        await self._send_op(ws, "subscribe", symbols)
        return None

    async def unsubscribe(self, ws: Any, symbols: list[str]) -> None:
        await self._send_op(ws, "unsubscribe", symbols)

    def parse(self, raw: str | bytes) -> list[dict]:
        m = orjson.loads(raw)
        if not isinstance(m, dict):
            return []
        if m.get("op") in ("subscribe", "unsubscribe") and m.get("success") is False:
            msg = str(m.get("ret_msg"))
            hit = next((sym for inst, sym in self.rev.items() if f"publicTrade.{inst}" in msg), None)
            if hit:
                self._reject(hit)
            else:
                logger.warning(f"[bybit] {m.get('op')} отклонён: {msg}")
            return []
        topic = m.get("topic")
        if not isinstance(topic, str) or not topic.startswith("publicTrade."):
            return []
        out: list[dict] = []
        for d in m.get("data") or []:
            symbol = self.rev.get(d.get("s"))
            if symbol is None:
                continue
            side = str(d["S"]).lower()  # Buy / Sell — сторона агрессора
            t = make_trade("bybit", symbol, float(d["p"]), float(d["v"]), int(d["T"]), side)
            if t:
                out.append(t)
        return out


class OkxConnector(BaseConnector):
    name = "okx"
    ws_ping_interval = None
    heartbeat_payload = "ping"  # OKX отвечает текстом "pong"

    def __init__(self, queue: asyncio.Queue) -> None:
        super().__init__(queue)
        self.rev: dict[str, str] = {}
        self.ct_val: dict[str, float] = {}
        self._ct_loaded_mono = 0.0

    def _on_symbols_changed(self) -> None:
        self.rev = {exchange_symbol("okx", s): s for s in self.desired}

    def url(self) -> str:
        return "wss://ws.okx.com:8443/ws/v5/public"

    async def _load_ct_vals(self) -> None:
        """Размер контракта (базового актива в 1 контракте) всех USDT-свопов — одним запросом. sz приходит в контрактах."""
        need = [i for i in self.rev if i not in self.ct_val]
        if not need:
            return
        if self._ct_loaded_mono and time.monotonic() - self._ct_loaded_mono < 300:
            return  # не долбим API: список уже загружали недавно
        self._ct_loaded_mono = time.monotonic()
        try:
            timeout = aiohttp.ClientTimeout(total=10)
            async with aiohttp.ClientSession(timeout=timeout) as session:
                async with session.get("https://www.okx.com/api/v5/public/instruments", params={"instType": "SWAP"}) as resp:
                    resp.raise_for_status()
                    data = await resp.json(content_type=None)
            for row in data["data"]:
                inst = row.get("instId", "")
                if inst.endswith("-USDT-SWAP"):
                    try:
                        val = float(row.get("ctVal") or 0) * float(row.get("ctMult") or 1)
                    except (TypeError, ValueError):
                        continue  # у части инструментов (пре-маркет, экспирация) ctVal пустой — пропускаем только их
                    if val > 0:
                        self.ct_val[inst] = val
            logger.info(f"[okx] размеры контрактов загружены: {len(self.ct_val)}")
        except Exception as e:
            logger.warning(f"[okx] не удалось загрузить размеры контрактов: {e!r}")
        for inst in need:
            if inst not in self.ct_val and inst in OKX_CT_VAL_FALLBACK:
                self.ct_val[inst] = OKX_CT_VAL_FALLBACK[inst]
                logger.warning(f"[okx] ctVal для {inst} не получен, использую запасной {OKX_CT_VAL_FALLBACK[inst]:g}")

    async def on_open(self, ws: Any) -> None:
        await self._load_ct_vals()

    async def subscribe(self, ws: Any, symbols: list[str]) -> Optional[list[str]]:
        await self._load_ct_vals()
        done: list[str] = []
        for s in symbols:
            inst = exchange_symbol("okx", s)
            if inst not in self.ct_val:  # без размера контракта объём был бы неверным — лучше пропустить
                logger.warning(f"[okx] {inst}: неизвестен размер контракта, пропускаю")
                continue
            await ws.send(orjson.dumps({"op": "subscribe", "args": [{"channel": "trades", "instId": inst}]}).decode())
            done.append(s)
            await asyncio.sleep(0.03)
        return done

    async def unsubscribe(self, ws: Any, symbols: list[str]) -> None:
        for s in symbols:
            await ws.send(orjson.dumps({"op": "unsubscribe", "args": [{"channel": "trades", "instId": exchange_symbol("okx", s)}]}).decode())
            await asyncio.sleep(0.03)

    def parse(self, raw: str | bytes) -> list[dict]:
        if raw in ("pong", b"pong"):
            return []
        m = orjson.loads(raw)
        if not isinstance(m, dict):
            return []
        event = m.get("event")
        if event == "error":
            msg = str(m.get("msg"))
            hit = next((sym for inst, sym in self.rev.items() if inst in msg), None)
            if hit:
                self._reject(hit)
            else:
                logger.error(f"[okx] ошибка: {m}")
            return []
        if event:
            return []
        arg = m.get("arg") or {}
        if arg.get("channel") != "trades":
            return []
        out: list[dict] = []
        for d in m.get("data") or []:
            inst = d.get("instId")
            symbol = self.rev.get(inst)
            ct = self.ct_val.get(inst)
            if symbol is None or ct is None:
                continue
            t = make_trade("okx", symbol, float(d["px"]), float(d["sz"]) * ct, int(d["ts"]), str(d["side"]).lower())
            if t:
                out.append(t)
        return out


def build_connectors(s: Settings, queue: asyncio.Queue) -> list[BaseConnector]:
    classes = {"binance": BinanceConnector, "bybit": BybitConnector, "okx": OkxConnector}
    return [classes[ex](queue) for ex in s.exchanges]


# =============================================================================
# 4. FOOTPRINT-СВЕЧИ
# =============================================================================

class _Acc:
    """Накопитель одной открытой свечи."""

    __slots__ = ("levels", "open", "high", "low", "close", "first_ts", "last_ts", "trades")

    def __init__(self) -> None:
        self.levels: dict[int, list[float]] = {}  # индекс уровня -> [buy, sell]
        self.open = self.high = self.low = self.close = 0.0
        self.first_ts = self.last_ts = 0
        self.trades = 0

    def add(self, idx: int, price: float, qty: float, ts: int, is_buy: bool) -> None:
        if self.trades == 0:
            self.open = self.high = self.low = self.close = price
            self.first_ts = self.last_ts = ts
        else:
            if price > self.high:
                self.high = price
            if price < self.low:
                self.low = price
            if ts < self.first_ts:      # сделки из разных бирж могут идти не по порядку
                self.first_ts = ts
                self.open = price
            if ts >= self.last_ts:
                self.last_ts = ts
                self.close = price
        self.trades += 1
        lv = self.levels.get(idx)
        if lv is None:
            lv = self.levels[idx] = [0.0, 0.0]
        lv[0 if is_buy else 1] += qty


class SeriesBuilder:
    """Строит footprint-свечи одной серии (биржа/символ/таймфрейм) по времени сделки."""

    def __init__(self, exchange: str, symbol: str, tf: str, tf_ms: int, step: float, grace_ms: int,
                 drop_first: bool = False) -> None:
        self.exchange, self.symbol, self.tf = exchange, symbol, tf
        self.drop_first = drop_first            # отбросить неполную первую свечу после старта
        self.first_bucket: Optional[int] = None
        self.tf_ms, self.step, self.grace_ms = tf_ms, step, grace_ms
        self.open: dict[int, _Acc] = {}
        self.max_ts = 0
        self.cvd = 0.0
        self.last_closed_bucket = -1
        self.late_dropped = 0

    def _level_idx(self, price: float) -> int:
        return math.floor(round(price / self.step, 6))

    def add(self, price: float, qty: float, ts: int, side: str) -> list[Candle]:
        bucket = ts - ts % self.tf_ms
        if bucket <= self.last_closed_bucket:
            self.late_dropped += 1
            return []
        if self.drop_first and self.first_bucket is None:
            self.first_bucket = bucket
        acc = self.open.get(bucket)
        if acc is None:
            acc = self.open[bucket] = _Acc()
        acc.add(self._level_idx(price), price, qty, ts, side == "buy")
        if ts > self.max_ts:
            self.max_ts = ts
        return self._close_ready(self.max_ts)

    def sweep(self, now_ms: int) -> list[Candle]:
        """Закрывает свечи, если сделок давно нет (watermark по локальным часам с запасом)."""
        return self._close_ready(now_ms - 3000)

    def _close_ready(self, watermark: int) -> list[Candle]:
        if not self.open:
            return []
        ready = sorted(b for b in self.open if b + self.tf_ms + self.grace_ms <= watermark)
        if not ready:
            return []
        out: list[Candle] = []
        for b in ready:
            acc = self.open.pop(b)
            if b == self.first_bucket:
                continue  # неполная свеча (бот стартовал посреди неё) — не считаем, чтобы не искажать дельту/CVD
            out.append(self._finalize(b, acc))
        self.last_closed_bucket = ready[-1]
        return out

    def _finalize(self, bucket: int, acc: _Acc) -> Candle:
        idxs = sorted(acc.levels)
        prices = [round(i * self.step, 10) for i in idxs]
        buys = [acc.levels[i][0] for i in idxs]
        sells = [acc.levels[i][1] for i in idxs]
        df = pl.DataFrame({"price": prices, "buy": buys, "sell": sells}).with_columns(
            (pl.col("buy") - pl.col("sell")).alias("delta"),
            (pl.col("buy") + pl.col("sell")).alias("total"),
        )
        buy_vol = float(df["buy"].sum())
        sell_vol = float(df["sell"].sum())
        poc = float(df["price"][int(df["total"].arg_max())])  # при равенстве — нижний уровень
        delta = buy_vol - sell_vol
        self.cvd += delta
        return Candle(
            exchange=self.exchange, symbol=self.symbol, tf=self.tf,
            open_ts=bucket, close_ts=bucket + self.tf_ms,
            open=acc.open, high=acc.high, low=acc.low, close=acc.close,
            volume=buy_vol + sell_vol, buy_volume=buy_vol, sell_volume=sell_vol,
            delta=delta, cvd=self.cvd, poc=poc,
            buy_sell_ratio=(buy_vol / sell_vol) if sell_vol > 0 else None,
            trades=acc.trades, step=self.step,
            clusters=list(zip(prices, buys, sells)),
        )


class CandleManager:
    def __init__(self, s: Settings) -> None:
        self.s = s
        self.builders: dict[SeriesKey, SeriesBuilder] = {}

    def _builder(self, exchange: str, symbol: str, tf: str, ref_price: Optional[float] = None) -> SeriesBuilder:
        key = (exchange, symbol, tf)
        b = self.builders.get(key)
        if b is None:
            b = self.builders[key] = SeriesBuilder(
                exchange, symbol, tf, self.s.timeframes[tf], self.s.step_for(symbol, ref_price), self.s.candle_grace_ms,
                drop_first=self.s.drop_partial_first_candle,
            )
        return b

    def seed(self, key: SeriesKey, cvd: float, last_open_ts: int, ref_price: Optional[float] = None) -> None:
        """Прогрев: продолжить CVD серии и не принимать сделки в уже сохранённые свечи."""
        b = self._builder(*key, ref_price)
        b.cvd = cvd
        b.last_closed_bucket = last_open_ts

    def drop_symbol(self, symbol: str) -> None:
        """Монета вышла из рейтинга: освобождаем память и сбрасываем автошаг (при возврате цена может быть другой)."""
        for k in [k for k in self.builders if k[1] == symbol]:
            del self.builders[k]
        self.s._auto_step.pop(symbol, None)

    def on_trade(self, t: dict, ref_price: Optional[float] = None) -> list[Candle]:
        out: list[Candle] = []
        exchanges = (t["exchange"], "ALL") if self.s.aggregate_all else (t["exchange"],)
        ref = ref_price or t["price"]
        for ex in exchanges:
            for tf in self.s.timeframes:
                out.extend(self._builder(ex, t["symbol"], tf, ref).add(t["price"], t["qty"], t["timestamp"], t["side"]))
        return out

    def sweep(self, now_ms: int) -> list[Candle]:
        out: list[Candle] = []
        for b in list(self.builders.values()):
            out.extend(b.sweep(now_ms))
        return out

    @property
    def late_dropped(self) -> int:
        return sum(b.late_dropped for b in self.builders.values())


# =============================================================================
# 5. ДЕТЕКТОРЫ СИГНАЛОВ
# =============================================================================

def _level(price: float, step: float) -> float:
    return math.floor(round(price / step, 6)) * step


def _longest_run(idxs: set[int]) -> list[int]:
    """Самая длинная последовательность подряд идущих целых индексов уровней (при равенстве — верхняя)."""
    best: list[int] = []
    cur: list[int] = []
    for i in sorted(idxs):
        cur = cur + [i] if cur and i == cur[-1] + 1 else [i]
        if len(cur) >= len(best):
            best = cur
    return best


class SignalEngine:
    def __init__(self, s: Settings) -> None:
        self.s = s
        self.hist: dict[SeriesKey, deque[Candle]] = defaultdict(lambda: deque(maxlen=s.history_len))

    def drop_symbol(self, symbol: str) -> None:
        """Монета вернулась в рейтинг после перерыва: старая история уже не про текущий момент."""
        for k in [k for k in self.hist if k[1] == symbol]:
            del self.hist[k]

    def on_candle(self, c: Candle) -> list[Signal]:
        h = self.hist[c.key]
        sigs: list[Signal] = []
        for det in (self._divergence, self._absorption, self._stacked, self._delta_threshold, self._cvd):
            try:
                sigs.extend(det(c, h))
            except Exception:
                logger.exception(f"Ошибка детектора {det.__name__} для {c.key}")
        if sigs and len(h) >= 5:  # относительный объём свечи (RVOL) — насколько она необычна для этой монеты
            recent = list(h)[-self.s.rvol_window:]
            avg = sum(x.volume for x in recent) / len(recent)
            if avg > 0:
                rv = c.volume / avg
                for sg in sigs:
                    sg.rvol = rv
        h.append(c)  # текущая свеча попадает в историю только после проверки
        return sigs

    @staticmethod
    def _sig(c: Candle, stype: str, direction: str, details: str, level: float = 0.0, level2: float = 0.0) -> Signal:
        return Signal(
            exchange=c.exchange, symbol=c.symbol, tf=c.tf, type=stype, direction=direction,
            price=c.close, delta=c.delta, cvd=c.cvd, volume=c.volume,
            candle_open_ts=c.open_ts, ts=c.close_ts, details=details,
            open=c.open, high=c.high, low=c.low, level=level, level2=level2,
        )

    # --- дельта-дивергенция ---------------------------------------------------
    def _divergence(self, c: Candle, h: deque[Candle]) -> list[Signal]:
        n = self.s.divergence_lookback
        if len(h) < n:
            return []
        prev = list(h)[-n:]
        out: list[Signal] = []
        hi = max(prev, key=lambda x: x.high)
        if c.high > hi.high and c.delta < hi.delta and c.cvd <= hi.cvd:
            out.append(self._sig(
                c, SIG_DIVERGENCE, "bear",
                f"Новый хай {_fmt_price(c.high)} (пред. {_fmt_price(hi.high)}), но Δ {_q(c.delta, True)} < {_q(hi.delta, True)}, "
                f"CVD {_q(c.cvd, True)} ≤ {_q(hi.cvd, True)}",
            ))
        lo = min(prev, key=lambda x: x.low)
        if c.low < lo.low and c.delta > lo.delta and c.cvd >= lo.cvd:
            out.append(self._sig(
                c, SIG_DIVERGENCE, "bull",
                f"Новый лоу {_fmt_price(c.low)} (пред. {_fmt_price(lo.low)}), но Δ {_q(c.delta, True)} > {_q(lo.delta, True)}, "
                f"CVD {_q(c.cvd, True)} ≥ {_q(lo.cvd, True)}",
            ))
        return out

    # --- абсорбция (пороги в долларах + доля объёма свечи: работает для любой монеты) ---
    def _absorption(self, c: Candle, h: deque[Candle]) -> list[Signal]:
        s = self.s
        step = c.step
        top = _level(c.high, step)
        bot = _level(c.low, step)
        close_lvl = _level(c.close, step)
        zone = max(s.absorption_zone_steps - 1, 0) * step
        eps = step * 1e-6
        min_share = s.absorption_cluster_share * c.volume

        best_bear: Optional[tuple[float, float, float]] = None
        best_bull: Optional[tuple[float, float, float]] = None
        for price, buy, sell in c.clusters:
            total = buy + sell
            if total * price < s.absorption_min_usd or total < min_share:
                continue
            # покупатели упёрлись в верх свечи и не смогли продавить уровень
            if (buy / total >= s.absorption_dominance and price >= top - zone - eps
                    and close_lvl <= price + eps):
                if best_bear is None or total > best_bear[1] + best_bear[2]:
                    best_bear = (price, buy, sell)
            # продавцы упёрлись в низ свечи и не смогли продавить уровень
            if (sell / total >= s.absorption_dominance and price <= bot + zone + eps
                    and close_lvl >= price - eps):
                if best_bull is None or total > best_bull[1] + best_bull[2]:
                    best_bull = (price, buy, sell)
        out: list[Signal] = []
        if best_bear:
            p, b, sl = best_bear
            out.append(self._sig(
                c, SIG_ABSORPTION, "bear",
                f"Кластер {_fmt_price(p)} (${(b + sl) * p:,.0f}): покупки {_q(b)} / продажи {_q(sl)} у хая {_fmt_price(c.high)}, цена не прошла выше",
                level=p,
            ))
        if best_bull:
            p, b, sl = best_bull
            out.append(self._sig(
                c, SIG_ABSORPTION, "bull",
                f"Кластер {_fmt_price(p)} (${(b + sl) * p:,.0f}): продажи {_q(sl)} / покупки {_q(b)} у лоу {_fmt_price(c.low)}, цена не прошла ниже",
                level=p,
            ))
        return out

    # --- стек дисбалансов (диагональное сравнение: покупки на уровне vs продажи уровнем ниже и наоборот) ---
    def _stacked(self, c: Candle, h: deque[Candle]) -> list[Signal]:
        s = self.s
        need, ratio, step = s.stacked_levels, s.stacked_ratio, c.step
        if step <= 0 or len(c.clusters) < need + 1:
            return []
        lv = {round(p / step): (p, b, sl) for p, b, sl in c.clusters}
        buy_imb: set[int] = set()
        sell_imb: set[int] = set()
        for i, (p, b, sl) in lv.items():
            below, above = lv.get(i - 1), lv.get(i + 1)
            if below and b > 0 and b * p >= s.stacked_min_usd and b >= ratio * below[2]:
                buy_imb.add(i)
            if above and sl > 0 and sl * p >= s.stacked_min_usd and sl >= ratio * above[1]:
                sell_imb.add(i)
        out: list[Signal] = []
        for flagged, direction, word in ((buy_imb, "bull", "покупок"), (sell_imb, "bear", "продаж")):
            run = _longest_run(flagged)
            if len(run) >= need:
                lo_p, hi_p = lv[run[0]][0], lv[run[-1]][0]
                out.append(self._sig(
                    c, SIG_STACKED, direction,
                    f"{len(run)} уровней подряд ({_fmt_price(lo_p)}–{_fmt_price(hi_p)}) с перевесом {word} ≥ {ratio:g}×",
                    level=lo_p, level2=hi_p,
                ))
        return out

    # --- пороговая дельта ----------------------------------------------------------
    def _delta_threshold(self, c: Candle, h: deque[Candle]) -> list[Signal]:
        m = self.s.delta_sigma_window_m
        if len(h) < m:
            return []
        deltas = [x.delta for x in list(h)[-m:]]
        std = pl.Series("d", deltas, dtype=pl.Float64).std()
        if not std or std <= 0:
            return []
        z = abs(c.delta) / std
        if z > self.s.delta_sigma_n:
            direction = "bull" if c.delta > 0 else "bear"
            return [self._sig(
                c, SIG_DELTA_THRESHOLD, direction,
                f"Δ {_q(c.delta, True)} = {z:.1f}σ (σ={_q(std)} за {m} свечей, порог {self.s.delta_sigma_n:g}σ)",
            )]
        return []

    # --- CVD: пересечение нуля и экстремумы ---------------------------------------------
    def _cvd(self, c: Candle, h: deque[Candle]) -> list[Signal]:
        out: list[Signal] = []
        if len(h) >= self.s.cvd_min_history:
            prev = h[-1]
            if prev.cvd < 0 <= c.cvd:
                out.append(self._sig(c, SIG_CVD_ZERO, "bull", f"CVD {_q(prev.cvd, True)} → {_q(c.cvd, True)} (вверх через 0)"))
            elif prev.cvd > 0 >= c.cvd:
                out.append(self._sig(c, SIG_CVD_ZERO, "bear", f"CVD {_q(prev.cvd, True)} → {_q(c.cvd, True)} (вниз через 0)"))
        w = self.s.cvd_extreme_window
        if len(h) >= w:
            vals = [x.cvd for x in list(h)[-w:]]
            if c.cvd > max(vals):
                out.append(self._sig(c, SIG_CVD_EXTREME, "bull", f"CVD {_q(c.cvd, True)} — максимум за {w} свечей"))
            elif c.cvd < min(vals):
                out.append(self._sig(c, SIG_CVD_EXTREME, "bear", f"CVD {_q(c.cvd, True)} — минимум за {w} свечей"))
        return out


# =============================================================================
# 6. ХРАНИЛИЩЕ DUCKDB
# =============================================================================

class Storage:
    """Буферизованная идемпотентная запись свечей и сигналов в DuckDB."""

    MAX_BUFFER = 200_000

    def __init__(self, path: str) -> None:
        self.path = path
        self.con: Any = None
        self.lock = threading.Lock()
        self.candle_buf: list[Candle] = []
        self.signal_buf: list[tuple[Signal, bool]] = []

    def _open(self) -> None:
        Path(self.path).parent.mkdir(parents=True, exist_ok=True)
        self.con = duckdb.connect(self.path)
        self.con.execute(
            """
            CREATE TABLE IF NOT EXISTS candles (
                exchange VARCHAR, symbol VARCHAR, tf VARCHAR, open_ts BIGINT,
                open DOUBLE, high DOUBLE, low DOUBLE, close DOUBLE,
                volume DOUBLE, buy_volume DOUBLE, sell_volume DOUBLE,
                delta DOUBLE, cvd DOUBLE, poc DOUBLE, buy_sell_ratio DOUBLE,
                trades INTEGER, clusters VARCHAR,
                PRIMARY KEY (exchange, symbol, tf, open_ts)
            )
            """
        )
        self.con.execute(
            """
            CREATE TABLE IF NOT EXISTS signals (
                uid VARCHAR PRIMARY KEY,
                ts_ms BIGINT, exchange VARCHAR, symbol VARCHAR, tf VARCHAR,
                type VARCHAR, direction VARCHAR, price DOUBLE, delta DOUBLE,
                cvd DOUBLE, volume DOUBLE, details VARCHAR, alerted BOOLEAN
            )
            """
        )
        self.con.execute("CREATE TABLE IF NOT EXISTS kv (k VARCHAR PRIMARY KEY, v VARCHAR)")

    async def init(self) -> None:
        await asyncio.to_thread(self._open)

    def add_candle(self, c: Candle) -> None:
        self.candle_buf.append(c)

    def add_signal(self, s: Signal, alerted: bool) -> None:
        self.signal_buf.append((s, alerted))

    def _write(self, candles: list[Candle], signals: list[tuple[Signal, bool]]) -> None:
        with self.lock:
            con = self.con
            con.execute("BEGIN TRANSACTION")
            try:
                if candles:
                    con.executemany(
                        "INSERT OR REPLACE INTO candles (exchange, symbol, tf, open_ts, open, high, low, close, "
                        "volume, buy_volume, sell_volume, delta, cvd, poc, buy_sell_ratio, trades, clusters) "
                        "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        [
                            (c.exchange, c.symbol, c.tf, c.open_ts, c.open, c.high, c.low, c.close,
                             c.volume, c.buy_volume, c.sell_volume, c.delta, c.cvd, c.poc, c.buy_sell_ratio,
                             c.trades, orjson.dumps(c.clusters).decode())
                            for c in candles
                        ],
                    )
                if signals:
                    con.executemany(
                        "INSERT OR IGNORE INTO signals (uid, ts_ms, exchange, symbol, tf, type, direction, "
                        "price, delta, cvd, volume, details, alerted) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        [
                            (s.uid, s.ts, s.exchange, s.symbol, s.tf, s.type, s.direction,
                             s.price, s.delta, s.cvd, s.volume, s.details, alerted)
                            for s, alerted in signals
                        ],
                    )
                con.execute("COMMIT")
            except Exception:
                with contextlib.suppress(Exception):
                    con.execute("ROLLBACK")
                raise

    async def flush(self) -> None:
        if not self.candle_buf and not self.signal_buf:
            return
        candles, self.candle_buf = self.candle_buf, []
        signals, self.signal_buf = self.signal_buf, []
        try:
            await asyncio.to_thread(self._write, candles, signals)
        except Exception:
            logger.exception("Ошибка записи в DuckDB — данные возвращены в буфер")
            self.candle_buf = (candles + self.candle_buf)[-self.MAX_BUFFER:]
            self.signal_buf = (signals + self.signal_buf)[-self.MAX_BUFFER:]

    def _recent(self, n: int) -> list[tuple]:
        with self.lock:
            return self.con.execute(
                "SELECT ts_ms, exchange, symbol, tf, type, direction, price, delta, cvd, alerted "
                "FROM signals ORDER BY ts_ms DESC, uid LIMIT ?",
                [n],
            ).fetchall()

    async def recent_signals(self, n: int) -> list[tuple]:
        await self.flush()
        return await asyncio.to_thread(self._recent, n)

    # --- служебные значения: привязка чата, пользовательские пороги ---
    def _kv_get(self, key: str) -> Optional[str]:
        with self.lock:
            row = self.con.execute("SELECT v FROM kv WHERE k = ?", [key]).fetchone()
        return row[0] if row else None

    def _kv_set(self, key: str, value: str) -> None:
        with self.lock:
            self.con.execute("INSERT OR REPLACE INTO kv (k, v) VALUES (?, ?)", [key, value])

    def _kv_delete(self, key: str) -> None:
        with self.lock:
            self.con.execute("DELETE FROM kv WHERE k = ?", [key])

    async def kv_get(self, key: str) -> Optional[str]:
        return await asyncio.to_thread(self._kv_get, key)

    async def kv_set(self, key: str, value: str) -> None:
        await asyncio.to_thread(self._kv_set, key, value)

    async def kv_delete(self, key: str) -> None:
        await asyncio.to_thread(self._kv_delete, key)

    # --- прогрев: последние свечи серий ---
    def _history(self, keys: list[SeriesKey], n: int) -> dict[SeriesKey, list[tuple]]:
        out: dict[SeriesKey, list[tuple]] = {}
        with self.lock:
            for ex, sym, tf in keys:
                rows = self.con.execute(
                    "SELECT open_ts, open, high, low, close, volume, buy_volume, sell_volume, delta, cvd, poc, trades "
                    "FROM candles WHERE exchange = ? AND symbol = ? AND tf = ? ORDER BY open_ts DESC LIMIT ?",
                    [ex, sym, tf, n],
                ).fetchall()
                if rows:
                    out[(ex, sym, tf)] = rows[::-1]  # по возрастанию времени
        return out

    async def history(self, keys: list[SeriesKey], n: int) -> dict[SeriesKey, list[tuple]]:
        await self.flush()
        return await asyncio.to_thread(self._history, keys, n)

    # --- статистика для /stats ---
    def _stats(self, since_ms: int, market_ex: str, tf: str) -> tuple[list[tuple], list[tuple]]:
        with self.lock:
            sig = self.con.execute(
                "SELECT type, direction, count(*) FROM ("
                "SELECT DISTINCT symbol, tf, type, direction, ts_ms FROM signals WHERE ts_ms >= ?"
                ") AS t GROUP BY type, direction ORDER BY type, direction",
                [since_ms],
            ).fetchall()
            mk = self.con.execute(
                "SELECT symbol, sum(volume), sum(delta), count(*), sum(volume * close) AS usd FROM candles "
                "WHERE exchange = ? AND tf = ? AND open_ts >= ? GROUP BY symbol ORDER BY usd DESC LIMIT 15",
                [market_ex, tf, since_ms],
            ).fetchall()
        return sig, mk

    async def stats(self, since_ms: int, market_ex: str, tf: str) -> tuple[list[tuple], list[tuple]]:
        await self.flush()
        return await asyncio.to_thread(self._stats, since_ms, market_ex, tf)

    def _close(self) -> None:
        with self.lock:
            if self.con is not None:
                self.con.close()
                self.con = None

    async def close(self) -> None:
        await asyncio.to_thread(self._close)


# =============================================================================
# 6b. ТОП РОСТА ЗА 24 Ч: ВСЕЛЕННАЯ МОНЕТ (публичные REST-тикеры, без ключей)
# =============================================================================

@dataclass(slots=True)
class Ticker:
    exchange: str
    symbol: str       # единый формат: PEPEUSDT
    base: str         # PEPE
    pct: float        # изменение цены за 24 ч, %
    last: float
    quote_vol: float  # оборот за 24 ч, USDT


@dataclass(slots=True)
class Ranked:
    symbol: str
    rank: int
    pct: float
    last: float
    quote_vol: float
    source: str


@dataclass
class UniverseChange:
    entered: list[str] = field(default_factory=list)      # начали отслеживать (данные)
    left: list[str] = field(default_factory=list)         # перестали отслеживать
    top_entered: list[str] = field(default_factory=list)  # вошли в строгий топ-N (алерты разрешены)
    top_left: list[str] = field(default_factory=list)


def parse_binance_tickers(data: Any) -> list[Ticker]:
    if not isinstance(data, list):
        raise ValueError(f"Binance: неожиданный ответ {str(data)[:80]}")
    out: list[Ticker] = []
    for r in data:
        try:
            sym = r["symbol"]
            if not sym.endswith("USDT") or len(sym) <= 4 or not sym.isascii():
                continue
            out.append(Ticker("binance", sym, sym[:-4], float(r["priceChangePercent"]),
                              float(r["lastPrice"]), float(r["quoteVolume"])))
        except (KeyError, ValueError, TypeError, AttributeError):
            continue
    if not out:
        raise ValueError("Binance: пустой список тикеров")
    return out


def parse_bybit_tickers(data: Any) -> list[Ticker]:
    if not isinstance(data, dict) or data.get("retCode") != 0:
        raise ValueError(f"Bybit: {data.get('retMsg') if isinstance(data, dict) else str(data)[:80]}")
    out: list[Ticker] = []
    for r in data["result"]["list"]:
        try:
            sym = r["symbol"]
            if not sym.endswith("USDT") or len(sym) <= 4 or "-" in sym or not sym.isascii():
                continue
            out.append(Ticker("bybit", sym, sym[:-4], float(r["price24hPcnt"]) * 100,
                              float(r["lastPrice"]), float(r["turnover24h"])))
        except (KeyError, ValueError, TypeError, AttributeError):
            continue
    if not out:
        raise ValueError("Bybit: пустой список тикеров")
    return out


def parse_okx_tickers(data: Any) -> list[Ticker]:
    if not isinstance(data, dict) or data.get("code") != "0":
        raise ValueError(f"OKX: {data.get('msg') if isinstance(data, dict) else str(data)[:80]}")
    out: list[Ticker] = []
    for r in data["data"]:
        try:
            inst = r["instId"]
            if not inst.endswith("-USDT-SWAP"):
                continue
            base = inst.split("-")[0]
            last, op = float(r["last"]), float(r["open24h"])
            pct = (last / op - 1) * 100 if op > 0 else 0.0
            out.append(Ticker("okx", base + "USDT", base, pct, last, float(r["volCcy24h"]) * last))
        except (KeyError, ValueError, TypeError, AttributeError):
            continue
    if not out:
        raise ValueError("OKX: пустой список тикеров")
    return out


TICKER_ENDPOINTS = {  # адреса пробуются по порядку (зеркала нужны, если основной домен режется провайдером)
    "binance": (("https://api.binance.com/api/v3/ticker/24hr", "https://data-api.binance.vision/api/v3/ticker/24hr"), None, parse_binance_tickers),
    "bybit": (("https://api.bybit.com/v5/market/tickers", "https://api.bytick.com/v5/market/tickers"), {"category": "linear"}, parse_bybit_tickers),
    "okx": (("https://www.okx.com/api/v5/market/tickers",), {"instType": "SWAP"}, parse_okx_tickers),
}


async def fetch_tickers(session: Any, exchange: str) -> list[Ticker]:
    urls, params, parser = TICKER_ENDPOINTS[exchange]
    err: Optional[BaseException] = None
    for url in urls:
        try:
            async with session.get(url, params=params) as resp:
                resp.raise_for_status()
                data = await resp.json(content_type=None)
            return parser(data)
        except Exception as e:  # пробуем зеркало
            err = e
    raise err if err else RuntimeError("нет адресов")


def _is_leveraged(base: str, bases: set[str]) -> bool:
    """Токены с плечом (BTCUP/BTCDOWN, BTC3L/BTC3S). JUP и т.п. не трогаем: префикс должен быть реальной монетой."""
    for suf in ("UP", "DOWN", "BULL", "BEAR"):
        if base.endswith(suf) and base[: -len(suf)] in bases:
            return True
    return bool(re.search(r"\d[LS]$", base))


class Universe:
    """Какие монеты отслеживаем. Режим gainers: топ-N по росту за 24 ч с гистерезисом; static: фиксированный список."""

    def __init__(self, s: Settings) -> None:
        self.s = s
        self.static = s.universe_mode == "static"
        self.members: set[str] = set(s.symbols) if self.static else set()  # по ним идут данные
        self.ranked: list[Ranked] = []            # рейтинг до N+буфер
        self.top: dict[str, Ranked] = {}          # строгий топ-N: по ним разрешены алерты
        self.available: dict[str, set[str]] = {}  # биржа -> какие монеты на ней торгуются
        self.ref_price: dict[str, float] = {}     # цена из рейтинга — опора для фильтра масштаба
        self.source = "список" if self.static else ""
        self.updated_mono = 0.0
        self.errors: dict[str, str] = {}
        self.fail_streak = 0
        self.guard_rejects = 0
        self.guard_logged: set[tuple[str, str]] = set()
        self.joined: dict[str, float] = {}        # когда монета вошла в набор (monotonic)
        self.refresh_event = asyncio.Event()      # «обнови рейтинг сейчас»

    def is_alertable(self, symbol: str) -> bool:
        return self.static or symbol in self.top

    def _eligible(self, t: Ticker, bases: set[str], member: bool = False) -> bool:
        s = self.s
        if t.base in s.exclude_bases or not (t.last > 0) or not math.isfinite(t.pct):
            return False
        if t.quote_vol < s.min_quote_volume_usd * (0.6 if member else 1.0):  # текущим участникам порог мягче
            return False
        return not _is_leveraged(t.base, bases)

    def apply_snapshots(self, snaps: dict[str, list[Ticker]]) -> Optional[UniverseChange]:
        """Снимки тикеров бирж -> рейтинг, членство и список изменений. None — ни один источник рейтинга не ответил."""
        s = self.s
        for ex, lst in snaps.items():
            if lst:
                self.available[ex] = {t.symbol for t in lst}
        src = next((ex for ex in s.rank_sources if snaps.get(ex)), None)
        if src is None:
            return None
        bases = {t.base for t in snaps[src]}
        cands = [t for t in snaps[src] if self._eligible(t, bases, t.symbol in self.members)]
        known = [self.available[e] for e in s.exchanges if e in self.available]
        if known:  # рейтинг только среди монет, по которым есть поток хотя бы на одной включённой бирже
            union = set().union(*known)
            cands = [t for t in cands if t.symbol in union]
        cands.sort(key=lambda t: t.pct, reverse=True)
        ranked = [Ranked(t.symbol, i + 1, t.pct, t.last, t.quote_vol, src) for i, t in enumerate(cands[: s.exit_rank])]
        return self._apply_ranked(ranked, src)

    def _apply_ranked(self, ranked: list[Ranked], source: str) -> UniverseChange:
        s = self.s
        top = {r.symbol: r for r in ranked if r.rank <= s.top_n}
        zone = {r.symbol for r in ranked if r.rank <= s.exit_rank}
        old_members, old_top = self.members, set(self.top)
        # гистерезис: входим по топ-N, выходим только за пределами топ-(N+буфер)
        now = time.monotonic()
        members = {m for m in old_members if m in zone or now - self.joined.get(m, 0.0) < s.min_dwell_seconds} | set(top)
        for m in members - old_members:
            self.joined[m] = now
        self.joined = {m: t for m, t in self.joined.items() if m in members}
        self.ranked, self.top, self.members = ranked, top, members
        self.ref_price = {sym: p for sym, p in self.ref_price.items() if sym in members}
        for r in ranked:
            self.ref_price[r.symbol] = r.last
        self.source = source
        self.updated_mono = time.monotonic()
        return UniverseChange(
            entered=sorted(members - old_members), left=sorted(old_members - members),
            top_entered=sorted(set(top) - old_top), top_left=sorted(old_top - set(top)),
        )

    async def refresh(self) -> Optional[UniverseChange]:
        """Скачивает тикеры бирж (параллельно) и пересчитывает рейтинг. None — не удалось."""
        if self.static:
            return None
        names = [e for e in dict.fromkeys(list(self.s.rank_sources) + list(self.s.exchanges)) if e in TICKER_ENDPOINTS]
        timeout = aiohttp.ClientTimeout(total=10)
        async with aiohttp.ClientSession(timeout=timeout) as session:
            results = await asyncio.gather(*(fetch_tickers(session, ex) for ex in names), return_exceptions=True)
        snaps: dict[str, list[Ticker]] = {}
        errors: dict[str, str] = {}
        for ex, res in zip(names, results):
            if isinstance(res, BaseException):
                errors[ex] = repr(res)
            else:
                snaps[ex] = res
        self.errors = errors
        change = self.apply_snapshots(snaps)
        if change is None:
            self.fail_streak += 1
            return None
        self.fail_streak = 0
        return change

    # --- кэш на случай, если API недоступен при старте ---
    def dump(self) -> dict:
        return {"ts": time.time(), "source": self.source,
                "ranked": [[r.symbol, r.rank, r.pct, r.last, r.quote_vol] for r in self.ranked]}

    def restore(self, d: dict) -> Optional[UniverseChange]:
        try:
            if time.time() - float(d.get("ts", 0)) > 6 * 3600:  # старше 6 часов — рейтинг неактуален
                return None
            ranked = [Ranked(str(a), int(b), float(c), float(e), float(f), "кэш") for a, b, c, e, f in d.get("ranked", [])]
        except (TypeError, ValueError):
            return None
        return self._apply_ranked(ranked, "кэш") if ranked else None


# =============================================================================
# 7. АЛЕРТЫ И TELEGRAM
# =============================================================================

def _fmt_price(p: float) -> str:
    """Цена: для дорогих монет 2 знака, для дешёвых — 4 значащие цифры (PEPE, SHIB и т.п.)."""
    a = abs(p)
    if a >= 100:
        return f"{p:,.2f}".replace(",", " ")
    if a <= 0 or not math.isfinite(a):
        return "0"
    dec = min(10, max(2, 3 - math.floor(math.log10(a))))
    return f"{p:.{dec}f}"


def _fmt_usd(x: float) -> str:
    a = abs(x)
    if a >= 1e9:
        return f"${x / 1e9:.2f}B"
    if a >= 1e6:
        return f"${x / 1e6:.1f}M"
    if a >= 1e3:
        return f"${x / 1e3:.1f}K"
    return f"${x:.0f}"


def _local_dt(ts_ms: int) -> datetime:
    """Время в часовом поясе компьютера, на котором запущен бот."""
    return datetime.fromtimestamp(ts_ms / 1000).astimezone()


def _fmt_time(ts_ms: int) -> str:
    dt = _local_dt(ts_ms)
    off = dt.utcoffset() or timedelta(0)
    mins = int(off.total_seconds() // 60)
    sign = "+" if mins >= 0 else "-"
    h, m = divmod(abs(mins), 60)
    tz = f"UTC{sign}{h}" + (f":{m:02d}" if m else "")
    return f"{dt:%d.%m.%Y %H:%M:%S} ({tz})"


_TF_UNITS = {"s": 1, "m": 60, "h": 3600, "d": 86400}
_TF_RU = {"s": "с", "m": "м", "h": "ч", "d": "д"}


def _tf_seconds(tf: str) -> int:
    try:
        return int(tf[:-1]) * _TF_UNITS[tf[-1]]
    except (ValueError, KeyError, IndexError):
        return 0


def _tf_ru(tf: str) -> str:
    return tf[:-1] + _TF_RU[tf[-1]] if tf and tf[-1] in _TF_RU else tf


def _q(x: float, sign: bool = False) -> str:
    """Количество/дельта: компактно (K/M/B) для больших значений, меньше знаков для крупных."""
    a = abs(x)
    s = "+" if sign else ""
    if a >= 1e9:
        return format(x / 1e9, s + ".2f") + "B"
    if a >= 1e6:
        return format(x / 1e6, s + ".2f") + "M"
    if a >= 1e3:
        return format(x / 1e3, s + ".1f") + "K"
    fmt = ".1f" if a >= 100 else ".2f" if a >= 1 else ".3f"
    return format(x, s + fmt)


def split_message(text: str, limit: int = 4000) -> list[str]:
    """Режет длинный текст по строкам под лимит Telegram (4096)."""
    chunks: list[str] = []
    cur = ""
    for line in text.split("\n"):
        while len(line) > limit:  # одна сверхдлинная строка
            if cur:
                chunks.append(cur)
                cur = ""
            chunks.append(line[:limit])
            line = line[limit:]
        if len(cur) + len(line) + 1 > limit and cur:
            chunks.append(cur)
            cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        chunks.append(cur)
    return chunks or [""]


GUIDE_TEXT = (
    "<b>Как читать сигналы</b>\n\n"
    "<b>Термины</b>\n"
    "• Δ (дельта) — перевес агрессивных покупок над продажами в свече. Плюс — давят покупатели, минус — продавцы.\n"
    "• CVD — накопленная дельта с момента запуска бота. Растёт — покупатели доминируют.\n"
    "• Кластер — объём на одном ценовом уровне внутри свечи.\n"
    "• σ — насколько дельта отличается от обычной (в стандартных отклонениях).\n\n"
    "<b>Сигналы</b>\n"
    "• Абсорбция — крупный объём бьёт в уровень, а цена не идёт дальше: кто-то крупный принимает удар. Возможен разворот.\n"
    "• Дивергенция — цена обновила экстремум, а дельта и CVD не подтвердили: движение «пустое». Возможен разворот.\n"
    "• Пороговая дельта — аномальный всплеск агрессии. Это импульс, догонять его не стоит.\n"
    "• Стек дисбалансов — несколько уровней подряд, где одна сторона кратно сильнее: агрессивный спрос или предложение. Зона становится поддержкой/сопротивлением.\n"
    "• CVD через ноль / экстремум — фоновые сигналы: показывают, кто сильнее, но сами по себе входа не дают.\n\n"
    "<b>Как читать алерт</b>\n"
    "• Заголовок — вердикт бота: LONG (покупка) или SHORT (продажа) и уверенность в %. Её дают совпавшие сигналы, биржи, таймфреймы, объём и положение цены в диапазоне.\n"
    "• «Почему» — какие именно сигналы и данные привели к вердикту.\n"
    "• Вход / Стоп / Цели — вход после закрытия свечи за уровнем, стоп за экстремумом сигнальной свечи, две цели (1.5R и 3R).\n"
    "• Сигнал приходит только когда совпали несколько разных детекторов И цена подтвердила движение закрытием свечи.\n"
    "• Пока идея по монете в работе, новых сигналов по ней нет — поэтому SHORT и LONG подряд не бывает. Бот сам сообщит, если сработал стоп или цель.\n"
    "• Противоречия бот не торгует: монета становится «спорной» и молчит. Порог уверенности: /set conf.\n\n"
    "Это подсказки для анализа, а не финансовые рекомендации. Всегда ограничивайте риск."
)


@dataclass
class Advice:
    headline: str
    what: str
    action: str
    confirm: str = ""
    cancel: str = ""
    max_strength: int = 3


def build_advice(sg: Signal) -> Advice:
    """Человеческое объяснение сигнала: что случилось, что делать, когда подтверждается/отменяется."""
    bull = sg.direction == "bull"
    tf = _tf_ru(sg.tf)
    hi = _fmt_price(sg.high) if sg.high > 0 else ""
    lo = _fmt_price(sg.low) if sg.low > 0 else ""
    op = _fmt_price(sg.open) if sg.open > 0 else ""
    lvl = _fmt_price(sg.level) if sg.level > 0 else ""

    def above(x: str, tail: str = "") -> str:
        return f"свеча {tf} закрывается выше {x}{tail}" if x else ""

    def below(x: str, tail: str = "") -> str:
        return f"свеча {tf} закрывается ниже {x}{tail}" if x else ""

    t = sg.type
    if t == SIG_ABSORPTION:
        at = f" у {lvl}" if lvl else ""
        if bull:
            return Advice(
                "Абсорбция продаж: возможен отскок вверх",
                f"Продавцы активно били по рынку{at}, но цена не смогла уйти ниже. "
                "Похоже, крупный игрок выкупает эти продажи лимитными заявками — падение выдыхается.",
                "Присмотреться к покупке от этого уровня. Входить сразу не нужно — дождитесь подтверждения.",
                above(hi),
                below(lvl or lo, " — абсорбции не было, идея отменяется"),
            )
        return Advice(
            "Абсорбция покупок: возможен откат вниз",
            f"Покупатели активно давили{at}, но цена не смогла пройти выше. "
            "Похоже, крупный игрок продаёт им навстречу лимитными заявками — рост выдыхается.",
            "Присмотреться к продаже или фиксации лонгов от этого уровня. Входить сразу не нужно — дождитесь подтверждения.",
            below(lo),
            above(hi, " — абсорбции не было, идея отменяется"),
        )

    if t == SIG_DIVERGENCE:
        if bull:
            return Advice(
                "Бычья дивергенция: возможен разворот вверх",
                "Цена обновила минимум, но продавцы давят слабее, чем на прошлом минимуме "
                "(дельта и CVD не подтвердили падение). Падение «пустое».",
                "Не открывать новые продажи на этом минимуме. Присмотреться к покупке после подтверждения.",
                above(hi),
                below(lo, " — продавцы снова сильнее"),
            )
        return Advice(
            "Медвежья дивергенция: возможен разворот вниз",
            "Цена обновила максимум, но покупатели давят слабее, чем на прошлом максимуме "
            "(дельта и CVD не подтвердили рост). Рост «пустой».",
            "Не покупать на этом максимуме. Присмотреться к фиксации лонгов или продаже после подтверждения.",
            below(lo),
            above(hi, " — покупатели снова сильнее"),
        )

    if t == SIG_DELTA_THRESHOLD:
        if bull:
            note = ""
            if sg.open > 0 and sg.price < sg.open:
                note = " Но цена при этом не выросла — возможно, покупки упёрлись в крупного продавца, осторожнее."
            return Advice(
                "Всплеск покупок (аномальная дельта)",
                "Покупатели давили заметно сильнее обычного: дельта свечи намного выше средней за последние свечи. "
                "Это импульс, а не сигнал разворота." + note,
                "Не догонять движение. Дождитесь отката или подтверждения продолжения.",
                above(hi, " — импульс продолжается"),
                below(op, " — импульс полностью отыгран"),
            )
        note = ""
        if sg.open > 0 and sg.price > sg.open:
            note = " Но цена при этом не упала — возможно, продажи упёрлись в крупного покупателя, осторожнее."
        return Advice(
            "Всплеск продаж (аномальная дельта)",
            "Продавцы давили заметно сильнее обычного: дельта свечи намного ниже средней за последние свечи. "
            "Это импульс, а не сигнал разворота." + note,
            "Не догонять движение. Дождитесь отката или подтверждения продолжения.",
            below(lo, " — импульс продолжается"),
            above(op, " — импульс полностью отыгран"),
        )

    if t == SIG_CVD_ZERO:
        if bull:
            return Advice(
                "CVD перешёл в плюс",
                "Накопленная дельта (с момента запуска бота) стала положительной: суммарно агрессивных покупок "
                "стало больше, чем продаж.",
                "Фоновый сигнал, не повод для входа сам по себе. Используйте как фильтр: пока CVD выше нуля, "
                "покупки приоритетнее продаж.",
                "",
                "CVD снова уходит ниже нуля — перевес пропал",
                max_strength=1,
            )
        return Advice(
            "CVD перешёл в минус",
            "Накопленная дельта (с момента запуска бота) стала отрицательной: суммарно агрессивных продаж "
            "стало больше, чем покупок.",
            "Фоновый сигнал, не повод для входа сам по себе. Используйте как фильтр: пока CVD ниже нуля, "
            "продажи приоритетнее покупок.",
            "",
            "CVD снова поднимается выше нуля — перевес пропал",
            max_strength=1,
        )

    if t == SIG_CVD_EXTREME:
        if bull:
            return Advice(
                "CVD на максимуме",
                "Накопленный перевес покупок обновил максимум за последние свечи — покупатели доминируют.",
                "Подтверждает силу роста. Ищите покупки на откатах, не торгуйте против этого движения.",
                "цена тоже обновляет максимум (если цена стоит или падает — это дивергенция, осторожнее)",
                below(lo),
                max_strength=2,
            )
        return Advice(
            "CVD на минимуме",
            "Накопленный перевес продаж обновил минимум за последние свечи — продавцы доминируют.",
            "Подтверждает силу падения. Ищите продажи на отскоках, не торгуйте против этого движения.",
            "цена тоже обновляет минимум (если цена стоит или растёт — это дивергенция, осторожнее)",
            above(hi),
            max_strength=2,
        )

    if t == SIG_STACKED:
        rng = f"{_fmt_price(sg.level)}–{_fmt_price(sg.level2)}" if sg.level > 0 and sg.level2 > 0 else "нескольких уровней"
        if bull:
            return Advice(
                "Стек дисбалансов покупок: агрессивный спрос",
                f"На нескольких ценовых уровнях подряд ({rng}) покупатели кратно перевешивают продавцов — это не случайная сделка, а напор покупателей.",
                f"Зона {rng} может стать поддержкой: ищите вход на откате к ней, а не вдогонку.",
                above(hi, " — спрос продолжается"),
                below(_fmt_price(sg.level) if sg.level > 0 else lo, " — зона не удержана"),
            )
        return Advice(
            "Стек дисбалансов продаж: агрессивное предложение",
            f"На нескольких ценовых уровнях подряд ({rng}) продавцы кратно перевешивают покупателей — это напор продавцов.",
            f"Зона {rng} может стать сопротивлением: ищите продажу/фиксацию на отскоке к ней, а не вдогонку.",
            below(lo, " — предложение продолжается"),
            above(_fmt_price(sg.level2) if sg.level2 > 0 else hi, " — зона отбита"),
        )

    return Advice(SIGNAL_TITLES.get(t, t), sg.details, "Проверьте график.")


STRENGTH_LABELS = {1: "●○○ слабый", 2: "●●○ средний", 3: "●●● сильный"}


@dataclass
class Situation:
    """Одна торговая ситуация (символ + тип + направление), возможно подтверждённая на нескольких ТФ и биржах."""

    symbol: str
    stype: str
    direction: str
    tfs: list[str]
    ordered: list[Signal]            # сигналы старшего ТФ по сериям (ALL первым)
    advice: Advice
    real: set[str]                   # реальные биржи, на которых сработало
    score: int                       # сила 1..3
    group_keys: list[tuple[str, str, str, str]]  # ключи дедупликации, вошедшие в ситуацию
    rank: Optional[Any] = None       # Ranked из рейтинга роста (если режим gainers)
    rvol: float = 0.0                # относительный объём сигнальной свечи

    @property
    def ref(self) -> Signal:
        return self.ordered[0]


def build_situations(groups: list[tuple[tuple[str, str, str, str], list[Signal]]], rvol_boost: float = 0.0) -> list[Situation]:
    # Одна ситуация (символ, тип, направление) на разных таймфреймах — один блок.
    merged: dict[tuple[str, str, str], list[Signal]] = {}
    keys: dict[tuple[str, str, str], list[tuple[str, str, str, str]]] = {}
    for key, sigs in groups:
        symbol, _tf, stype, direction = key
        k3 = (symbol, stype, direction)
        merged.setdefault(k3, []).extend(sigs)
        keys.setdefault(k3, []).append(key)

    out: list[Situation] = []
    for (symbol, stype, direction), sigs in merged.items():
        tfs = sorted({sg.tf for sg in sigs}, key=_tf_seconds)
        main_tf = tfs[-1]  # старший таймфрейм — главный: от него считаются уровни
        per_ex: dict[str, Signal] = {}
        for sg in sigs:
            if sg.tf == main_tf:
                per_ex[sg.exchange] = sg
        ordered = sorted(per_ex.values(), key=lambda x: (x.exchange != "ALL", x.exchange))
        adv = build_advice(ordered[0])
        real = {sg.exchange for sg in sigs if sg.exchange != "ALL"}
        rv = max((sg.rvol for sg in sigs if sg.tf == main_tf), default=0.0)
        score = 1 + (1 if len(tfs) > 1 else 0) + (1 if len(real) >= 2 else 0) + (1 if rvol_boost > 0 and rv >= rvol_boost else 0)
        score = max(1, min(score, adv.max_strength))
        out.append(Situation(symbol, stype, direction, tfs, ordered, adv, real, score, keys[(symbol, stype, direction)], rvol=rv))
    return out


def render_situation(sit: Situation, total_exchanges: int) -> str:
    ref, adv = sit.ref, sit.advice
    base = sit.symbol[:-4] if sit.symbol.endswith("USDT") else sit.symbol
    main_tf = sit.tfs[-1]
    ex_txt = (f"{len(sit.real)} из {total_exchanges} бирж ({', '.join(sorted(sit.real))})"
              if sit.real else "агрегат всех бирж")
    icon = "🟢" if sit.direction == "bull" else "🔴"
    lines = [
        f"{icon} <b>{html.escape(sit.symbol)}</b> · {'+'.join(_tf_ru(t) for t in sit.tfs)} · <b>{adv.headline}</b>",
        f"Цена: {_fmt_price(ref.price)}",
        "",
        "<b>Что произошло</b>",
        adv.what,
        "",
        "<b>Что делать</b>",
        adv.action,
    ]
    if sit.rank is not None:
        r = sit.rank
        lines.insert(2, f"🏆 #{r.rank} в топе роста: {r.pct:+.1f}% за 24ч · оборот {_fmt_usd(r.quote_vol)}")
    if adv.confirm:
        lines.append(f"✅ Подтверждение: {adv.confirm}")
    if adv.cancel:
        lines.append(f"❌ Отмена: {adv.cancel}")
    lines += [
        "",
        f"Сила сигнала: {STRENGTH_LABELS[sit.score]} — таймфреймы {', '.join(_tf_ru(t) for t in sit.tfs)}; {ex_txt}"
        + (f"; объём свечи ×{sit.rvol:.1f} от обычного" if sit.rvol >= 2 else ""),
        "",
        f"<b>Цифры</b> (таймфрейм {_tf_ru(main_tf)})",
    ]
    for sg in sit.ordered:
        name = "Все биржи вместе" if sg.exchange == "ALL" else sg.exchange
        lines.append(
            f"• {html.escape(name)}: Δ {_q(sg.delta, True)} · CVD {_q(sg.cvd, True)} · объём {_q(sg.volume)} {html.escape(base)}"
        )
    if ref.details:
        lines.append(f"<i>{html.escape(ref.details)}</i>")
    lines.append(f"🕒 {_fmt_time(ref.ts)}")
    return "\n".join(lines)


def render_situations(sits: list[Situation], total_exchanges: int) -> str:
    body = "\n\n———\n\n".join(render_situation(x, total_exchanges) for x in sits)
    return body + "\n\nℹ️ /guide — как читать сигналы · не финансовый совет"


# --- ВЕРДИКТ: единый итог анализа по монете (направление + причины + план) ---------------------------

SIGNAL_WEIGHTS = {
    SIG_ABSORPTION: 3.0, SIG_DIVERGENCE: 3.0, SIG_STACKED: 3.0,
    SIG_DELTA_THRESHOLD: 2.0, SIG_CVD_EXTREME: 1.5, SIG_CVD_ZERO: 1.0,
}
REVERSAL_TYPES = {SIG_ABSORPTION, SIG_DIVERGENCE}  # «разворотные»: цена упёрлась, остальные — «импульсные»


@dataclass
class Verdict:
    symbol: str
    direction: str
    confidence: int
    price: float
    reasons: list[str]
    tf: str
    trigger: float
    stop: float
    targets: list[float]
    ts: int
    sits: list[Situation]
    rank: Optional[Any] = None
    confirmed: bool = False

    @property
    def keys(self) -> list[tuple[str, str, str, str]]:
        return [k for x in self.sits for k in x.group_keys]


def _atr(engine: Any, symbol: str, tf: str, n: int = 14) -> float:
    """Средний истинный размах свечи (ATR) по истории серии; 0 — данных мало."""
    h = engine.hist.get(("ALL", symbol, tf)) if engine is not None else None
    if not h or len(h) < 5:
        return 0.0
    cs = list(h)[-(n + 1):]
    trs = [max(c.high - c.low, abs(c.high - p.close), abs(c.low - p.close)) for p, c in zip(cs, cs[1:])]
    return sum(trs) / len(trs) if trs else 0.0


def _trend_pts(engine: Any, s: Settings, symbol: str, direction: str) -> tuple[float, list[str]]:
    """Тренд старшего таймфрейма: сигнал против сильного движения штрафуется, по тренду — поощряется."""
    tf = max(s.timeframes, key=_tf_seconds)
    h = engine.hist.get(("ALL", symbol, tf)) if engine is not None else None
    if not h or len(h) < 9:
        return 0.0, []
    cs = list(h)[-12:]
    atr = _atr(engine, symbol, tf)
    if atr <= 0:
        return 0.0, []
    z = (cs[-1].close - cs[0].close) / atr
    up = z > 0
    if abs(z) >= 2.5 and up != (direction == "bull"):
        return -2.0, []  # против сильного тренда: нужно куда больше доказательств
    if abs(z) >= 1.5 and up == (direction == "bull"):
        return 0.75, [f"Тренд {_tf_ru(tf)} в ту же сторону"]
    return 0.0, []


def _sit_weight(x: Situation, rvol_boost: float, mult: Optional[dict] = None) -> float:
    w = SIGNAL_WEIGHTS.get(x.stype, 1.0) * (mult.get(x.stype, 1.0) if mult else 1.0)
    w *= 1.0 + 0.5 * (len(x.tfs) - 1)                      # подтверждён на нескольких таймфреймах
    w *= 1.0 + 0.2 * (min(max(len(x.real), 1), 3) - 1)     # …и на нескольких биржах
    if rvol_boost > 0 and x.rvol >= rvol_boost:
        w += 0.5
    return w


def _context(engine: Any, symbol: str, direction: str, tf: str, reversal: bool) -> tuple[float, list[str]]:
    """Рыночный контекст из истории свечей: где находится цена и куда давили последние свечи."""
    pts, notes = 0.0, []
    h = engine.hist.get(("ALL", symbol, tf)) if engine is not None else None
    if not h or len(h) < 12:
        return pts, notes
    cs = list(h)[-30:]
    hi, lo = max(c.high for c in cs), min(c.low for c in cs)
    bull = direction == "bull"
    if hi > lo:
        pos = (cs[-1].close - lo) / (hi - lo)
        if reversal and not bull and pos >= 0.85:
            pts += 1.0; notes.append(f"Цена у верха диапазона последних {len(cs)} свечей {_tf_ru(tf)} — есть куда падать")
        elif reversal and bull and pos <= 0.15:
            pts += 1.0; notes.append(f"Цена у низа диапазона последних {len(cs)} свечей {_tf_ru(tf)} — есть куда расти")
        elif not reversal and bull and pos >= 0.85:
            pts += 1.0; notes.append(f"Цена у верха диапазона последних {len(cs)} свечей — идёт пробой вверх")
        elif not reversal and not bull and pos <= 0.15:
            pts += 1.0; notes.append(f"Цена у низа диапазона последних {len(cs)} свечей — идёт пробой вниз")
    if not reversal:
        d3 = sum(c.delta for c in cs[-3:])
        if (bull and d3 > 0) or (not bull and d3 < 0):
            pts += 1.0; notes.append(f"Давление держится 3 свечи подряд: Δ {_q(d3, True)}")
    return pts, notes


def _short_reason(x: Situation) -> str:
    """Одна короткая причина без «сырых» цифр: что именно увидел бот и на каких таймфреймах."""
    sg, bull, t = x.ref, x.direction == "bull", x.stype
    tfs = "+".join(_tf_ru(tf) for tf in x.tfs)
    if t == SIG_ABSORPTION:
        txt = f"Продажи поглощены у {_fmt_price(sg.level)} — покупатель держит уровень" if bull else f"Покупки поглощены у {_fmt_price(sg.level)} — продавец держит уровень"
    elif t == SIG_DIVERGENCE:
        txt = "Новый лоу без подтверждения: продавцы выдохлись (Δ и CVD сильнее)" if bull else "Новый хай без подтверждения: покупатели выдохлись (Δ и CVD слабее)"
    elif t == SIG_STACKED:
        side = "покупок" if bull else "продаж"
        txt = f"Стек дисбалансов {side}: {_fmt_price(sg.level)}–{_fmt_price(sg.level2)}" if sg.level > 0 and sg.level2 > 0 else f"Стек дисбалансов {side}"
    elif t == SIG_DELTA_THRESHOLD:
        m = re.search(r"=\s*([\d.]+)σ", sg.details or "")
        txt = f"Всплеск агрессивных {'покупок' if bull else 'продаж'}" + (f" ({m.group(1)}σ)" if m else "")
    elif t == SIG_CVD_EXTREME:
        txt = "CVD на максимуме — перевес покупателей" if bull else "CVD на минимуме — перевес продавцов"
    elif t == SIG_CVD_ZERO:
        txt = "CVD перешёл в плюс" if bull else "CVD перешёл в минус"
    else:
        txt = SIGNAL_TITLES.get(t, t)
    return f"{txt} · {tfs}"


def build_verdicts(sits: list[Situation], engine: Any, s: Settings) -> list[Verdict]:
    """Сводит ситуации по монете в один вердикт LONG/SHORT. Противоречивые сигналы дают «нет вердикта»."""
    by_sym: dict[str, list[Situation]] = {}
    for x in sits:
        by_sym.setdefault(x.symbol, []).append(x)
    out: list[Verdict] = []
    for symbol, group in by_sym.items():
        score = {"bull": 0.0, "bear": 0.0}
        for x in group:
            score[x.direction] += _sit_weight(x, s.rvol_boost, s.type_mult)
        lead_dir = "bull" if score["bull"] >= score["bear"] else "bear"
        lead, opp = score[lead_dir], score["bear" if lead_dir == "bull" else "bull"]
        if opp >= 0.6 * lead and opp > 0:
            logger.info(f"{symbol}: противоречивые сигналы (за {lead:.1f} / против {opp:.1f}) — вердикт не выдан")
            continue
        mine = sorted((x for x in group if x.direction == lead_dir), key=lambda x: -_sit_weight(x, s.rvol_boost, s.type_mult))
        top = mine[0]
        main = max((x for x in mine), key=lambda x: (_tf_seconds(x.tfs[-1]), _sit_weight(x, s.rvol_boost, s.type_mult)))
        sg = main.ref
        tf = main.tfs[-1]
        ctx_pts, notes = _context(engine, symbol, lead_dir, tf, top.stype in REVERSAL_TYPES)
        trend_pts, trend_notes = _trend_pts(engine, s, symbol, lead_dir)
        notes += trend_notes
        pts = lead - 0.8 * opp + ctx_pts + trend_pts
        conf = int(round(95 * (1 - math.exp(-max(pts, 0.0) / 4.0))))

        reasons: list[str] = [_short_reason(x) for x in mine]
        real = sorted({e for x in mine for e in x.real})
        rv = max(x.rvol for x in mine)
        conf_parts = []
        if len(real) >= 2:
            conf_parts.append(f"{len(real)} из {len(s.exchanges)} бирж ({', '.join(real)})")
        if rv >= 2:
            conf_parts.append(f"объём ×{rv:.1f} от обычного")
        if conf_parts:
            reasons.append("Подтверждено: " + " · ".join(conf_parts))
        reasons += notes

        # план сделки от сигнальной свечи
        price = sg.price
        rng = max((sg.high - sg.low) if sg.high > sg.low else 0.0, price * 0.001)
        buf = 0.1 * rng
        min_r = max(price * s.min_stop_pct, s.stop_atr_mult * _atr(engine, symbol, tf))  # стоп не ближе рыночного «шума»
        if lead_dir == "bear":
            ext = max([v for v in (sg.high, sg.level2, sg.level) if v > 0] or [price * 1.004])
            stop = max(ext + buf, price + min_r)
            trigger = sg.low if 0 < sg.low <= price else price
            r = stop - price
            targets = [price - s.tp1_r * r, price - s.tp2_r * r]
        else:
            ext = min([v for v in (sg.low, sg.level) if v > 0] or [price * 0.996])
            stop = min(ext - buf, price - min_r)
            trigger = sg.high if sg.high >= price else price
            r = price - stop
            targets = [price + s.tp1_r * r, price + s.tp2_r * r]
        out.append(Verdict(symbol, lead_dir, conf, price, reasons[:6], tf, trigger, stop, targets, sg.ts, mine, rank=None))
    return out


def _pct_from(price: float, level: float) -> str:
    return f"{(level / price - 1) * 100:+.2f}%" if price else ""


def render_verdict(v: Verdict) -> str:
    bull = v.direction == "bull"
    icon, word = ("🟢", "LONG") if bull else ("🔴", "SHORT")
    head = f"{icon} <b>{html.escape(v.symbol)} — {word}</b> · {v.confidence}%"
    sub = f"💰 {_fmt_price(v.price)}"
    if v.rank is not None:
        sub += f" · 🏆 #{v.rank.rank} ({v.rank.pct:+.1f}% за 24ч)"
    side = "выше" if bull else "ниже"
    lines = [head, sub, "", "<b>Почему</b>"]
    lines += [f"• {html.escape(x)}" for x in v.reasons]
    entry = (f"Вход: по рынку — свеча {_tf_ru(v.tf)} закрылась {side} {_fmt_price(v.trigger)}, движение подтверждено"
             if v.confirmed else f"Вход: {_tf_ru(v.tf)} закрывается {side} {_fmt_price(v.trigger)}")
    lines += [
        "",
        entry,
        f"Стоп {_fmt_price(v.stop)} ({_pct_from(v.price, v.stop)}) · Цели {_fmt_price(v.targets[0])} / {_fmt_price(v.targets[1])}",
        "После цели 1 — стоп в безубыток",
        f"🕒 {_fmt_time(v.ts)}",
    ]
    return "\n".join(lines)


def render_verdicts(vs: list[Verdict]) -> str:
    return "\n\n———\n\n".join(render_verdict(v) for v in vs)


def format_alert(groups: list[tuple[tuple[str, str, str, str], list[Signal]]], total_exchanges: int = 3) -> str:
    return render_situations(build_situations(groups), total_exchanges)


def render_footprint(c: Candle, max_rows: int = 36) -> str:
    """Текстовая «лесенка» footprint-свечи: продажи × покупки │ дельта, POC и дисбалансы."""
    rows = sorted(c.clusters, key=lambda r: r[0], reverse=True)  # цена сверху вниз
    note = ""
    if len(rows) > max_rows:
        poc_i = min(range(len(rows)), key=lambda i: abs(rows[i][0] - c.poc))
        start = max(0, min(poc_i - max_rows // 2, len(rows) - max_rows))
        rows = rows[start:start + max_rows]
        note = f"\nПоказаны {max_rows} уровней вокруг POC (всего {len(c.clusters)})."
    min_lvl = 0.03 * c.volume  # дисбаланс отмечаем только на заметных уровнях
    body = []
    for price, buy, sell in rows:
        mark = ""
        if abs(price - c.poc) < c.step / 2:
            mark += " ◄POC"
        if buy + sell >= min_lvl:
            if buy > 0 and buy >= 3 * sell:
                mark += " ▲"
            elif sell > 0 and sell >= 3 * buy:
                mark += " ▼"
        body.append(f"{_fmt_price(price):>10} │ {_q(sell):>8} × {_q(buy):<8} │ {_q(buy - sell, True):>8}{mark}")
    ex = "все биржи" if c.exchange == "ALL" else c.exchange
    head = (
        f"<b>{html.escape(c.symbol)}</b> · {_tf_ru(c.tf)} · {html.escape(ex)}\n"
        f"Свеча закрыта: {_fmt_time(c.close_ts)}\n"
        f"O {_fmt_price(c.open)} · H {_fmt_price(c.high)} · L {_fmt_price(c.low)} · C {_fmt_price(c.close)}\n"
        f"Δ {_q(c.delta, True)} · CVD {_q(c.cvd, True)} · объём {_q(c.volume)} · POC {_fmt_price(c.poc)}"
    )
    legend = "продажи × покупки │ дельта;  ▲▼ — дисбаланс от 300%"
    return head + "\n<pre>" + html.escape("\n".join(body)) + "</pre>" + note + "\n" + legend


HELP_TEXT = (
    "<b>Команды</b>\n"
    "/menu — меню с кнопками\n"
    "/trade — автоторговля Bybit (ключи, объём, стоп/тейк, безубыток)\n"
    "/top [N] — топ роста за 24 ч и готовность монет\n"
    "/deriv [МОНЕТА] — фандинг, OI, ликвидации, лонги/шорты по биржам (Coinalyze)\n"
    "/test [тип] [bull|bear|all] — прислать тестовый алерт\n"
    "/status — состояние потоков\n"
    "/signals N — последние N сигналов\n"
    "/footprint [символ] [тф] [биржа] — футпринт последней свечи\n"
    "/stats [часы] — статистика сигналов и рынка\n"
    "/pause, /resume — пауза/возобновление алертов\n"
    "/thresholds — пороги и фильтры\n"
    "/set — изменить порог на лету\n"
    "/mute, /unmute — отключить/включить тип сигнала\n"
    "/guide — как читать сигналы\n"
    "/unbind — отвязать этот чат"
)

SET_HELP = (
    "<b>Изменение порогов на лету</b> (сохраняется между перезапусками)\n"
    "<code>/set sigma 3</code> — порог пороговой дельты в σ (0.5–10)\n"
    "<code>/set dedup 10</code> — не чаще одного алерта на ситуацию за N минут\n"
    "<code>/set dominance 70</code> — доля доминирования в абсорбции, %\n"
    "<code>/set absorb 50000</code> — мин. кластер для абсорбции, $\n"
    "<code>/set stack 4</code> — стек дисбалансов от N уровней подряд (2–10)\n"
    "<code>/set top 15</code> — сколько монет из топа роста отслеживать\n"
    "<code>/set buffer 5</code> — запас: монета выпадает, только уйдя ниже топ-(N+запас)\n"
    "<code>/set minvol 5</code> — мин. оборот монеты за 24 ч, млн $\n"
    "<code>/set conf 70</code> — присылать вердикты с уверенностью ≥ 70% (10–95)\n"
    "<code>/set strength 2</code> — присылать только сигналы силы ≥ 2 (1–3)\n"
    "<code>/set reset</code> — вернуть значения по умолчанию\n"
    "Отключить тип сигнала: <code>/mute absorption</code> (absorption, divergence, delta, cvdzero, cvdextreme, stacked)"
)

BOT_COMMANDS = [
    ("menu", "Меню с кнопками"),
    ("trade", "Автоторговля Bybit: настройки"),
    ("top", "Топ роста за 24 ч: /top 20"),
    ("deriv", "Деривативы монеты: /deriv BTCUSDT"),
    ("test", "Тестовый алерт: /test absorption bull"),
    ("status", "Состояние потоков и бота"),
    ("signals", "Последние сигналы: /signals 10"),
    ("footprint", "Футпринт последней свечи: /footprint BTCUSDT 5m"),
    ("stats", "Статистика за N часов: /stats 24"),
    ("pause", "Пауза алертов"),
    ("resume", "Возобновить алерты"),
    ("thresholds", "Пороги и фильтры"),
    ("set", "Изменить порог: /set sigma 3"),
    ("mute", "Отключить тип сигнала"),
    ("unmute", "Включить тип сигнала"),
    ("guide", "Как читать сигналы"),
]


class _Args:
    """Заглушка CommandObject: позволяет кнопкам вызывать обычные команды."""

    def __init__(self, args: Optional[str] = None) -> None:
        self.args = args


CONF_LEVELS = (50, 60, 70, 80, 90)


class TelegramService:
    def __init__(self, s: Settings) -> None:
        self.s = s
        self.chat_id: Optional[int] = s.telegram_chat_id
        self.chat_locked = s.telegram_chat_id is not None  # задан в .env — командами не меняется
        self.app: Optional["App"] = None
        self.bot: Optional[Bot] = None
        self.dp: Optional[Dispatcher] = None
        self.router = Router()
        self._await: Optional[dict] = None  # ожидание свободного ввода (ключи, числа)
        if s.telegram_token:
            try:
                self.bot = Bot(token=s.telegram_token, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
                self.dp = Dispatcher()
                self.dp.include_router(self.router)
            except Exception as e:
                logger.error(f"Telegram отключён: некорректный токен ({e!r})")
                self.bot = None
        else:
            logger.warning("Telegram отключён: токен не задан")

    @property
    def enabled(self) -> bool:
        return self.bot is not None

    async def load_binding(self, storage: Storage) -> None:
        """Подхватывает ранее привязанный чат из БД (если он не задан в .env)."""
        if self.chat_id is None:
            v = await storage.kv_get("chat_id")
            if v:
                with contextlib.suppress(ValueError):
                    self.chat_id = int(v)
        if not self.bot:
            return
        if self.chat_id is None:
            logger.warning("Чат не привязан. Откройте бота в Telegram и отправьте ему /start — привязка произойдёт автоматически.")
        else:
            logger.info(f"Алерты идут в чат {self.chat_id}")

    def bind(self, app: "App") -> None:
        self.app = app
        r = self.router.message
        r.register(self.cmd_start, Command("start", "help"))
        r.register(self.cmd_menu, Command("menu"))
        r.register(self.cmd_id, Command("id"))
        r.register(self.cmd_guide, Command("guide"))
        r.register(self.cmd_status, Command("status"))
        r.register(self.cmd_top, Command("top"))
        r.register(self.cmd_deriv, Command("deriv"))
        r.register(self.cmd_test, Command("test"))
        r.register(self.cmd_signals, Command("signals"))
        r.register(self.cmd_footprint, Command("footprint", "fp"))
        r.register(self.cmd_stats, Command("stats"))
        r.register(self.cmd_pause, Command("pause"))
        r.register(self.cmd_resume, Command("resume"))
        r.register(self.cmd_thresholds, Command("thresholds"))
        r.register(self.cmd_set, Command("set"))
        r.register(self.cmd_mute, Command("mute"))
        r.register(self.cmd_unmute, Command("unmute"))
        r.register(self.cmd_unbind, Command("unbind"))
        r.register(self.cmd_trade, Command("trade"))
        r.register(self.cmd_cancel, Command("cancel"))
        r.register(self.on_text, F.text)  # последним: команды обрабатываются раньше
        self.router.callback_query.register(self.on_menu, F.data.startswith("m:"))

    # --- отправка ---
    async def send(self, text: str) -> bool:
        if not self.bot or self.chat_id is None:
            return False
        ok = True
        for chunk in split_message(text):
            for _ in range(3):
                try:
                    await self.bot.send_message(self.chat_id, chunk)
                    break
                except TelegramRetryAfter as e:
                    await asyncio.sleep(float(e.retry_after) + 1)
                except Exception as e:
                    logger.warning(f"Не удалось отправить сообщение в Telegram: {e!r}")
                    ok = False
                    break
            else:
                ok = False
        return ok

    # --- авторизация ---
    def _allowed(self, message: Message) -> bool:
        return self.chat_id is not None and message.chat.id == self.chat_id

    def _owner(self, message: Message) -> bool:
        """Торговые команды и ввод ключей — только из привязанного ЛИЧНОГО чата владельца."""
        return self._allowed(message) and getattr(message.chat, "type", "private") == "private"

    async def _deny(self, message: Message) -> None:
        """Чат не привязан -> подсказка. Чужим чатам при привязанном боте не отвечаем."""
        if self.chat_id is None:
            await message.answer("Чат ещё не привязан. Отправьте /start — я привяжу этот чат для алертов.")

    # --- команды ---
    async def cmd_start(self, message: Message) -> None:
        if self.chat_id is None:  # автоматическая привязка: первый написавший /start
            self.chat_id = message.chat.id
            logger.info(f"Чат привязан автоматически: {self.chat_id}")
            try:
                await self.app.storage.kv_set("chat_id", str(self.chat_id))
            except Exception:
                logger.exception("Не удалось сохранить привязку чата (после перезапуска нужно будет снова нажать /start)")
            await message.answer("✅ Чат привязан — сюда будут приходить алерты.\n\n" + HELP_TEXT)
            await message.answer(self.menu_text(), reply_markup=self.menu_kb())
            return
        if not self._allowed(message):
            return
        await message.answer(HELP_TEXT)
        await message.answer(self.menu_text(), reply_markup=self.menu_kb())

    # --- кнопочное меню ---
    def menu_text(self, page: str = "main") -> str:
        a, s, u = self.app, self.s, self.app.universe
        if page == "conf":
            return f"<b>🎚 Порог уверенности</b>\nСейчас: ≥ {s.min_confidence}%. Чем выше — тем реже и надёжнее алерты."
        if page == "mute":
            return "<b>🔕 Типы сигналов</b>\nНажмите на тип, чтобы включить или выключить его (в БД сигналы сохраняются всегда)."
        state = "⏸ пауза" if a.alerts.paused else "▶️ работает"
        coins = f"список · {len(u.members)}" if u.static else f"топ-{s.top_n} роста · в работе {len(u.members)}"
        feeds = " ".join(("🟢" if c.stats.connected else "🔴") + c.label for c in a.connectors)
        return (
            "<b>📡 Orderflow-бот</b>\n"
            f"├ Статус: {state}\n├ Монеты: {coins}\n├ Уверенность: ≥ {s.min_confidence}%\n"
            f"├ Потоки: {feeds}\n└ Алертов отправлено: {a.alerts.alerts_sent}"
        )

    def menu_kb(self, page: str = "main") -> InlineKeyboardMarkup:
        b = InlineKeyboardButton
        if page == "conf":
            rows = [[b(text=("✅ " if lvl == self.s.min_confidence else "") + f"{lvl}%", callback_data=f"m:conf:{lvl}") for lvl in CONF_LEVELS],
                    [b(text="◀️ Назад", callback_data="m:main")]]
        elif page == "mute":
            items = [b(text=("🔕 " if t in self.s.muted_types else "✅ ") + title, callback_data=f"m:mute:{t}") for t, title in SIGNAL_TITLES.items()]
            rows = [items[i:i + 2] for i in range(0, len(items), 2)] + [[b(text="◀️ Назад", callback_data="m:main")]]
        else:
            paused = self.app.alerts.paused
            rows = [
                [b(text="📈 Топ роста", callback_data="m:top"), b(text="📊 Статус", callback_data="m:status")],
                [b(text="🔴 Тест SHORT", callback_data="m:test:bear"), b(text="🟢 Тест LONG", callback_data="m:test:bull")],
                [b(text="▶️ Продолжить" if paused else "⏸ Пауза", callback_data="m:pause"), b(text="🎚 Уверенность", callback_data="m:conf")],
                [b(text="🧾 Сигналы", callback_data="m:signals"), b(text="🦶 Футпринт", callback_data="m:fp"), b(text="📉 Статистика", callback_data="m:stats")],
                [b(text="⚙️ Пороги", callback_data="m:thr"), b(text="🔕 Типы", callback_data="m:mute"), b(text="📖 Гайд", callback_data="m:guide")],
                [b(text="🤖 Автоторговля Bybit", callback_data="m:tr:page:main")],
            ]
        return InlineKeyboardMarkup(inline_keyboard=rows)

    async def _show(self, msg: Message, page: str) -> None:
        with contextlib.suppress(Exception):  # «message is not modified» и т.п. — не ошибка
            await msg.edit_text(self.menu_text(page), reply_markup=self.menu_kb(page))

    async def cmd_menu(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        await message.answer(self.menu_text(), reply_markup=self.menu_kb())

    async def on_menu(self, cb: CallbackQuery) -> None:
        msg = cb.message
        if msg is None or not self._allowed(msg):
            with contextlib.suppress(Exception):
                await cb.answer()
            return
        parts = (cb.data or "").split(":")
        act, arg = (parts[1] if len(parts) > 1 else "main"), (parts[2] if len(parts) > 2 else "")
        note: Optional[str] = None
        try:
            if act == "main":
                await self._show(msg, "main")
            elif act == "conf":
                if arg.isdigit():
                    note = set_param(self.s, "conf", [arg])
                    await self.app.save_overrides()
                await self._show(msg, "conf")
            elif act == "mute":
                if arg in SIGNAL_TITLES:
                    if arg in self.s.muted_types:
                        self.s.muted_types.discard(arg)
                    else:
                        self.s.muted_types.add(arg)
                    await self.app.save_overrides()
                await self._show(msg, "mute")
            elif act == "pause":
                self.app.alerts.paused = not self.app.alerts.paused
                note = "Алерты на паузе" if self.app.alerts.paused else "Алерты возобновлены"
                await self._show(msg, "main")
            elif act == "top":
                await self.cmd_top(msg, _Args())
            elif act == "status":
                await self.cmd_status(msg)
            elif act == "test":
                await self.cmd_test(msg, _Args("long" if arg == "bull" else "short"))
            elif act == "signals":
                await self.cmd_signals(msg, _Args("5"))
            elif act == "fp":
                await self.cmd_footprint(msg, _Args(""))
            elif act == "stats":
                await self.cmd_stats(msg, _Args("24"))
            elif act == "thr":
                await self.cmd_thresholds(msg)
            elif act == "guide":
                await self.cmd_guide(msg)
            elif act == "tr":
                note = await self.on_trade(msg, parts[2:])
        except Exception:
            logger.exception(f"Ошибка кнопки меню {cb.data}")
            note = "Ошибка, подробности в логе"
        finally:
            with contextlib.suppress(Exception):
                await cb.answer(note)

    # --- меню автоторговли ---
    def trade_text(self, page: str = "main") -> str:
        t = self.app.trader
        c = t.cfg
        if page == "confirm_live":
            return ("<b>⚠️ Переключение на LIVE</b>\nБот будет торговать РЕАЛЬНЫМИ деньгами по ключам live-аккаунта. "
                    "Рекомендую сначала проверить всё на testnet. Продолжить?")
        if page == "confirm_on":
            return (f"<b>⚠️ Включить автоторговлю на LIVE?</b>\nКаждый подтверждённый сигнал (уверенность ≥ {c.min_conf}%) будет открывать позицию "
                    f"{c.size_usdt:g} USDT ×{c.leverage} с реальными деньгами. Убытки возможны.")
        if page == "confirm_close":
            return f"<b>🚨 Закрыть все позиции бота?</b>\nОткрыто: {len(t.trades)}. Закрытие — рыночными ордерами."
        if page == "pick:profile":
            return ("<b>🎛 Профиль активности</b>\nОдним нажатием задаёт пороги уверенности, R:R и число совпавших детекторов.\n"
                    + "\n".join(f"• {v[0]}: вход при уверенности ≥ {v[1]}%, R:R ≥ {v[2]:g}, детекторов ≥ {v[4]}, блок по позиционированию при −{v[5]}, стены стакана {'блокируют' if v[6] else 'не блокируют'}" for v in TRADE_PROFILES.values())
                    + "\nЧем «активнее», тем чаще сделки и тем больше ложных входов. Тренд, позиционирование и стоп-серия остаются.")
        if page.startswith("pick:"):
            name = page.split(":", 1)[1]
            if name in TRADE_PARAMS:
                field, _typ, lo, hi, title = TRADE_PARAMS[name]
                return f"<b>{html.escape(title)}</b>\nСейчас: {getattr(c, field):g} · допустимо {lo:g}–{hi:g}.\nВыберите или нажмите «✏️ Своё»."
            if name == "dir":
                return "<b>🧭 Направление</b>\nКакие сигналы торговать."
            if name == "levels":
                return ("<b>📐 Откуда брать стоп и тейк</b>\n• Авто (рекомендуется) — для КАЖДОЙ сделки бот строит карту уровней по свечам 15м/1ч/4ч: стоп за ближайшей опорой, тейк перед ближайшим сопротивлением. Если до сопротивления не хватает потенциала на нужный R:R или сделка против тренда — она пропускается.\n"
                        "• Вручную — фиксированные % от входа.")
        return t.status_text()

    def trade_kb(self, page: str = "main") -> InlineKeyboardMarkup:
        b = InlineKeyboardButton
        t = self.app.trader
        c = t.cfg
        back = [b(text="◀️ Назад", callback_data="m:tr:page:main")]
        if page in ("confirm_live", "confirm_on", "confirm_close"):
            ok = {"confirm_live": "m:tr:env_ok:live", "confirm_on": "m:tr:on_ok", "confirm_close": "m:tr:closeall_ok"}[page]
            return InlineKeyboardMarkup(inline_keyboard=[[b(text="✅ Да", callback_data=ok), b(text="✖️ Отмена", callback_data="m:tr:page:main")]])
        if page == "pick:profile":
            rows = [[b(text=("✅ " if c.profile == k else "") + v[0], callback_data=f"m:tr:prof:{k}")] for k, v in TRADE_PROFILES.items()]
            return InlineKeyboardMarkup(inline_keyboard=rows + [back])
        if page.startswith("pick:"):
            name = page.split(":", 1)[1]
            if name in TRADE_PARAMS:
                cur = getattr(c, TRADE_PARAMS[name][0])
                row = [b(text=("✅ " if float(v) == float(cur) else "") + f"{v:g}", callback_data=f"m:tr:set:{name}:{v:g}") for v in TRADE_PRESETS.get(name, ())]
                extra = [[b(text=("✅ " if c.lev_max else "") + "🚀 Максимальное плечо инструмента", callback_data="m:tr:levmax")]] if name == "lev" else []
                return InlineKeyboardMarkup(inline_keyboard=[row, [b(text="✏️ Своё", callback_data=f"m:tr:ask:{name}")], *extra, back])
            if name == "dir":
                opts = [("both", "Лонг и шорт"), ("long", "Только лонг"), ("short", "Только шорт")]
                rows = [[b(text=("✅ " if c.direction == k else "") + lab, callback_data=f"m:tr:set:dir:{k}")] for k, lab in opts]
                return InlineKeyboardMarkup(inline_keyboard=rows + [back])
            if name == "levels":
                opts = [("analysis", "🤖 Авто (потенциал по структуре)"), ("fixed", "Вручную: фикс. %")]
                rows = [[b(text=("✅ " if c.levels == k else "") + lab, callback_data=f"m:tr:set:levels:{k}")] for k, lab in opts]
                return InlineKeyboardMarkup(inline_keyboard=rows + [back])
        rows = [
            [b(text="🔑 Ключи API", callback_data="m:tr:keys"), b(text="🔌 Проверить", callback_data="m:tr:check")],
            [b(text=f"💵 Объём {c.size_usdt:g}", callback_data="m:tr:page:pick:size"), b(text="⚡ Плечо: МАКС" if c.lev_max else f"⚡ Плечо ×{c.leverage}", callback_data="m:tr:page:pick:lev")],
            ([b(text="🤖 Стоп и тейк: АВТО", callback_data="m:tr:page:pick:levels"), b(text=f"⚖️ R:R ≥ {c.min_rr:g}", callback_data="m:tr:page:pick:rr")] if c.levels == "analysis" else
             [b(text=f"🛑 Стоп {c.sl_pct:g}%", callback_data="m:tr:page:pick:sl"), b(text=f"🎯 Тейк {c.tp_pct:g}%", callback_data="m:tr:page:pick:tp")]),
            [b(text="🔒 Безубыток: " + ("ВКЛ" if c.be else "выкл"), callback_data="m:tr:be"), b(text=f"📍 Порог БУ {c.be_pct:g}%", callback_data="m:tr:page:pick:befrac")],
            [b(text="🧭 Направление", callback_data="m:tr:page:pick:dir"), b(text="📐 Режим: " + ("авто" if c.levels == "analysis" else "вручную"), callback_data="m:tr:page:pick:levels")],
            [b(text=("🎚 Уверенность: ≥" + str(c.min_conf) + "%") if self.app.s.use_confidence else "🎚 Уверенность: выкл (анализ)", callback_data="m:tr:usconf"), b(text=f"📦 Макс. поз. {c.max_positions}", callback_data="m:tr:page:pick:max")],
            [b(text="💰 Закрыть при +" + (f"{c.take_usdt:g}$" if c.take_usdt > 0 else "выкл"), callback_data="m:tr:page:pick:takeusd"),
             b(text="⏱ Время " + (f"{c.max_hold_h:g}ч" if c.max_hold_h > 0 else "выкл"), callback_data="m:tr:page:pick:hold"),
             b(text="📈 Трейлинг " + (f"{c.trail_pct:g}%" if c.trail_pct > 0 else "выкл"), callback_data="m:tr:page:pick:trail")],
            [b(text="🎛 Профиль: " + TRADE_PROFILES.get(c.profile, TRADE_PROFILES["balanced"])[0].split(" —")[0], callback_data="m:tr:page:pick:profile")],
            [b(text="🎯 Вход: " + {"confirm": "подтверждение", "retest": "откат (лимитка)"}.get(c.entry_mode, "рынок"), callback_data="m:tr:entry"), b(text=f"⏳ Ждать {c.retest_minutes} мин", callback_data="m:tr:page:pick:retmin")],
            [b(text=f"📊 Оценка входа ≥ {c.entry_q}/10", callback_data="m:tr:page:pick:eq"), b(text=f"💧 Оборот ≥ {c.min_turnover_m:g}M", callback_data="m:tr:page:pick:minto")],
            [b(text="📚 Стакан+RPI: " + ("вкл" if c.book_ws else "выкл"), callback_data="m:tr:bookws"), b(text="🟡 Binance-топы: " + ("вкл" if c.binance_data else "выкл"), callback_data="m:tr:bndata")],
            [b(text="🧱 Стены: " + ("блок" if c.wall_block else "игнор"), callback_data="m:tr:wall"), b(text=f"🧠 Блок при −{c.edge_block}", callback_data="m:tr:page:pick:eblock")],
            [b(text="🪫 Мало потенциала: " + (f"вход 1:{c.fallback_rr:g}" if c.rr_fallback else "пропуск"), callback_data="m:tr:fb"), b(text="⚖️ R:R 1:N", callback_data="m:tr:page:pick:fbrr")],
            [b(text="🧠 Позиционирование (фандинг/OI/BTC): " + ("вкл" if c.edge_filter else "выкл"), callback_data="m:tr:edge"),
             b(text="📊 Coinalyze: " + ("вкл" if c.coinalyze else "выкл"), callback_data="m:tr:coin")],
            [b(text="🛡 Стоп-серия", callback_data="m:tr:page:pick:streak"), b(text="📏 Макс. стоп", callback_data="m:tr:page:pick:maxsl"), b(text="🧭 Тренд: " + ("вкл" if c.trend_filter else "выкл"), callback_data="m:tr:trend")],
            [b(text="🧯 Дневной лимит убытка", callback_data="m:tr:page:pick:maxloss"), b(text="🔂 Одна сделка: " + ("ВКЛ" if c.single else "выкл"), callback_data="m:tr:single")],
            [b(text="🌐 Сеть: " + ("LIVE 🔴" if c.env == "live" else "TESTNET"), callback_data="m:tr:env:" + ("testnet" if c.env == "live" else "live")),
             b(text="⏹ Выключить" if c.enabled else "▶️ Включить", callback_data="m:tr:off" if c.enabled else "m:tr:on")],
            [b(text="📋 Позиции", callback_data="m:tr:pos"), b(text="🚨 Закрыть всё", callback_data="m:tr:closeall")],
            [b(text="◀️ В меню", callback_data="m:main")],
        ]
        return InlineKeyboardMarkup(inline_keyboard=rows)

    async def _show_trade(self, msg: Message, page: str = "main") -> None:
        with contextlib.suppress(Exception):
            await msg.edit_text(self.trade_text(page), reply_markup=self.trade_kb(page))

    async def cmd_trade(self, message: Message) -> None:
        if not self._owner(message):
            return await self._deny(message)
        await message.answer(self.trade_text(), reply_markup=self.trade_kb())

    async def cmd_cancel(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        self._await = None
        await message.answer("Ввод отменён.")

    async def on_trade(self, msg: Message, p: list[str]) -> Optional[str]:
        """Кнопки автоторговли: m:tr:<действие>[:аргументы]. Возвращает короткое уведомление для всплывающей подсказки."""
        t = self.app.trader
        if not self._owner(msg):
            return "Доступно только владельцу в личном чате"
        act, a = (p[0] if p else "page"), p[1:]
        note: Optional[str] = None
        if act == "page":
            await self._show_trade(msg, ":".join(a) if a else "main")
        elif act == "set" and len(a) >= 2:
            try:
                note = t.set_param(a[0], a[1])
                await t.save_cfg()
            except ValueError as e:
                note = str(e)
            await self._show_trade(msg, "main")
        elif act == "ask" and a and a[0] in TRADE_PARAMS:
            self._await = {"kind": "param", "name": a[0], "t": time.monotonic()}
            await msg.answer(f"Введите число — {html.escape(TRADE_PARAMS[a[0]][4])} (или /cancel):")
        elif act == "levmax":
            t.cfg.lev_max = not t.cfg.lev_max
            await t.save_cfg()
            note = "Плечо: максимальное для монеты (ликвидация может быть ближе стопа!)" if t.cfg.lev_max else f"Плечо: ×{t.cfg.leverage}"
            await self._show_trade(msg, "pick:lev")
        elif act == "prof" and a and a[0] in TRADE_PROFILES:
            note = t.apply_profile(a[0])
            await t.save_cfg()
            await self.app.save_overrides()
            await self._show_trade(msg, "main")
        elif act == "entry":
            nxt = {"confirm": "retest", "retest": "market", "market": "confirm"}
            t.cfg.entry_mode = nxt.get(t.cfg.entry_mode, "confirm")
            await t.save_cfg()
            note = "Вход: " + {"confirm": "по подтверждению 5m", "retest": "лимитка на откате", "market": "рынком сразу"}[t.cfg.entry_mode]
            await self._show_trade(msg, "main")
        elif act == "usconf":
            self.app.s.use_confidence = not self.app.s.use_confidence
            await self.app.save_overrides()
            note = "Порог уверенности " + ("ВКЛ" if self.app.s.use_confidence else "выключен: вход решает анализ")
            await self._show_trade(msg, "main")
        elif act == "bndata":
            t.cfg.binance_data = not t.cfg.binance_data
            await t.save_cfg()
            note = "Топ-трейдеры Binance в оценке: " + ("вкл" if t.cfg.binance_data else "выкл")
            await self._show_trade(msg, "main")
        elif act == "bookws":
            t.cfg.book_ws = not t.cfg.book_ws
            await t.save_cfg()
            note = "Живой стакан + RPI + ликвидации в подтверждении входа: " + ("вкл" if t.cfg.book_ws else "выкл")
            await self._show_trade(msg, "main")
        elif act == "wall":
            t.cfg.wall_block = not t.cfg.wall_block
            await t.save_cfg()
            note = "Стены стакана: " + ("блокируют/сжимают" if t.cfg.wall_block else "игнорируются")
            await self._show_trade(msg, "main")
        elif act == "fb":
            t.cfg.rr_fallback = not t.cfg.rr_fallback
            await t.save_cfg()
            note = "Мало потенциала: " + (f"входить с R:R 1:{t.cfg.fallback_rr:g}" if t.cfg.rr_fallback else "пропускать сделку")
            await self._show_trade(msg, "main")
        elif act == "coin":
            t.cfg.coinalyze = not t.cfg.coinalyze
            await t.save_cfg()
            note = "Coinalyze " + ("включён" if t.cfg.coinalyze else "выключен")
            await self._show_trade(msg, "main")
        elif act == "edge":
            t.cfg.edge_filter = not t.cfg.edge_filter
            await t.save_cfg()
            note = "Фильтр позиционирования " + ("включён" if t.cfg.edge_filter else "выключен")
            await self._show_trade(msg, "main")
        elif act == "trend":
            t.cfg.trend_filter = not t.cfg.trend_filter
            await t.save_cfg()
            note = "Тренд-фильтр " + ("включён" if t.cfg.trend_filter else "выключен")
            await self._show_trade(msg, "main")
        elif act == "single":
            t.cfg.single = not t.cfg.single
            await t.save_cfg()
            note = "Одна сделка за раз: " + ("вкл" if t.cfg.single else "выкл")
            await self._show_trade(msg, "main")
        elif act == "be":
            t.cfg.be = not t.cfg.be
            await t.save_cfg()
            note = "Безубыток " + ("включён" if t.cfg.be else "выключен")
            await self._show_trade(msg, "main")
        elif act == "keys":
            self._await = {"kind": "key", "env": t.cfg.env, "t": time.monotonic()}
            await msg.answer(
                f"🔑 <b>Ключи Bybit ({t.cfg.env})</b>\nСоздайте API-ключ {'на testnet.bybit.com' if t.cfg.env == 'testnet' else 'на bybit.com'}: "
                "права только <b>Trade</b> (Contract/Derivatives: Orders и Positions) и <b>без вывода средств</b>. Привязка к IP не обязательна.\n\n"
                "Отправьте <b>API Key</b> (затем <b>API Secret</b>) — можно двумя сообщениями или одним: «key secret» через пробел. Я удалю их из чата. Отмена: /cancel")
        elif act == "check":
            await msg.answer("⏳ Проверяю подключение к Bybit...")
            await msg.answer(await t.check_keys())
        elif act == "env" and a:
            if t.trades:
                note = "Сначала закройте открытые позиции"
            elif a[0] == "live":
                await self._show_trade(msg, "confirm_live")
            else:
                t.cfg.env, t.cfg.enabled = "testnet", False
                await t.save_cfg()
                note = "Сеть: testnet (автоторговля выключена)"
                await self._show_trade(msg, "main")
        elif act == "env_ok":
            if t.trades:
                note = "Сначала закройте открытые позиции"
            else:
                t.cfg.env, t.cfg.enabled = "live", False
                await t.save_cfg()
                note = "Сеть: LIVE. Автоторговля выключена — включите вручную"
            await self._show_trade(msg, "main")
        elif act == "on":
            if not t.has_keys():
                note = "Сначала введите API-ключи"
                await self._show_trade(msg, "main")
            elif t.cfg.env == "live":
                await self._show_trade(msg, "confirm_on")
            else:
                note = await self._enable_trading(True)
                await self._show_trade(msg, "main")
        elif act == "on_ok":
            note = await self._enable_trading(True) if t.has_keys() else "Сначала введите API-ключи"
            await self._show_trade(msg, "main")
        elif act == "off":
            note = await self._enable_trading(False)
            await self._show_trade(msg, "main")
        elif act == "pos":
            await msg.answer(await t.positions_text())
        elif act == "closeall":
            await self._show_trade(msg, "confirm_close")
        elif act == "closeall_ok":
            n = await t.close_all()
            note = f"Отправлено закрытие: {n}"
            await self._show_trade(msg, "main")
        return note

    async def _enable_trading(self, on: bool) -> str:
        t = self.app.trader
        t.cfg.enabled = on
        await t.save_cfg()
        if on:
            await t.sync_time()
        return "Автоторговля включена" if on else "Автоторговля выключена (открытые позиции остаются с биржевыми SL/TP)"

    async def on_text(self, message: Message) -> None:
        """Свободный ввод для меню: API-ключи и числовые значения. Всё остальное игнорируется."""
        if not self._owner(message):
            return
        st = self._await
        if not st:
            return
        if time.monotonic() - st["t"] > 300:
            self._await = None
            return
        text = (message.text or "").strip()
        if text.startswith("/"):
            return
        t = self.app.trader
        kind = st["kind"]
        if kind in ("key", "secret"):
            with contextlib.suppress(Exception):
                await message.delete()  # ключи не должны оставаться в истории чата
            pair = re.split(r"[\s:;,]+", text)
            if kind == "key" and len(pair) == 2 and all(re.fullmatch(r"[A-Za-z0-9]{8,64}", x) for x in pair):
                st, text, kind = {"kind": "secret", "env": st["env"], "key": pair[0]}, pair[1], "secret"
            if not re.fullmatch(r"[A-Za-z0-9]{8,64}", text):
                return await message.answer("Не похоже на ключ (только латинские буквы и цифры). Отправьте ещё раз или /cancel.")
            if kind == "key":
                self._await = {"kind": "secret", "env": st["env"], "key": text, "t": time.monotonic()}
                return await message.answer("✅ Key принят. Теперь отправьте <b>API Secret</b> (сообщение тоже удалю).")
            t.set_keys(st["env"], st["key"], text)
            await t.save_keys()
            self._await = None
            await message.answer("⏳ Ключи сохранены, проверяю...")
            await message.answer(await t.check_keys())
            await message.answer(self.trade_text(), reply_markup=self.trade_kb())
        elif kind == "param":
            try:
                note = t.set_param(st["name"], text)
            except ValueError as e:
                return await message.answer(f"❌ {html.escape(str(e))}. Попробуйте ещё раз или /cancel.")
            self._await = None
            await t.save_cfg()
            await message.answer("✅ " + html.escape(note))
            await message.answer(self.trade_text(), reply_markup=self.trade_kb())

    async def cmd_unbind(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        if self.chat_locked:
            return await message.answer("Чат задан через TELEGRAM_CHAT_ID в .env — отвязать командой нельзя.")
        await message.answer("Чат отвязан. Отправьте /start из нужного чата, чтобы привязать заново.")
        self.chat_id = None
        with contextlib.suppress(Exception):
            await self.app.storage.kv_delete("chat_id")

    async def cmd_id(self, message: Message) -> None:
        await message.answer(f"chat_id: <code>{message.chat.id}</code>")

    async def cmd_guide(self, message: Message) -> None:
        await message.answer(GUIDE_TEXT)

    async def cmd_status(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        await message.answer(self.app.status_text())

    async def cmd_deriv(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        sym = (command.args or "BTCUSDT").split()[0]
        for chunk in split_message(await self.app.trader.deriv_text(sym)):
            await message.answer(chunk)

    async def cmd_top(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        n = None
        if command.args:
            with contextlib.suppress(ValueError, IndexError):
                n = int(command.args.split()[0])
        for chunk in split_message(self.app.top_text(n)):
            await message.answer(chunk)

    def build_test_alert(self, stype: str, direction: str) -> str:
        """Синтетический сигнал по реальной монете из топа — в точности тот же путь рендера, что у боевых алертов."""
        s, u = self.app.s, self.app.universe
        sym = u.ranked[0].symbol if u.ranked else (sorted(u.members)[0] if u.members else "BTCUSDT")
        p = u.ref_price.get(sym) or {"BTCUSDT": 65000.0, "ETHUSDT": 3200.0}.get(sym, 1.0)
        bull = direction == "bull"
        sgn = 1 if bull else -1
        now = int(time.time() * 1000)
        tfs = list(s.timeframes)[:2]
        exs = [("ALL", 1.0), ("okx" if "okx" in s.exchanges else s.exchanges[0], 0.6)]
        groups = []
        for tf in tfs:
            sigs = []
            for ex, k in exs:
                level = p * (0.998 if bull else 1.002)
                sg = Signal(
                    exchange=ex, symbol=sym, tf=tf, type=stype, direction=direction, price=p,
                    delta=sgn * 120.0 * k, cvd=sgn * 560.0 * k, volume=900.0 * k,
                    candle_open_ts=now - 60_000, ts=now, details="Тестовые данные (не рыночный сигнал)",
                    open=p * (1.003 if bull else 0.997), high=p * 1.004, low=p * 0.996, level=level,
                    level2=p * (1.001 if bull else 1.0), rvol=4.0,
                )
                sigs.append(sg)
            groups.append(((sym, tf, stype, direction), sigs))
        sits = build_situations(groups, s.rvol_boost)
        vs = build_verdicts(sits, None, s)
        for v in vs:
            v.rank = u.top.get(v.symbol)
        return (
            "🧪 <b>ТЕСТ</b> — условные данные\n\n"
            + render_verdicts(vs)
        )

    async def cmd_test(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        toks = (command.args or "").lower().split()
        direction = "bull" if any(t in ("bull", "long", "buy") for t in toks) else "bear"
        types = [t for t in (resolve_signal_type(x) for x in toks) if t]
        if "all" in toks:
            types = [x for x in SIGNAL_TITLES]
        elif not types:
            if toks and not any(t in ("bull", "bear", "long", "short", "buy", "sell") for t in toks):
                return await message.answer(f"Использование: <code>/test absorption bull</code>\nТипы: {TYPE_NAMES_HELP}, all\nНаправление: bull или bear")
            types = [SIG_ABSORPTION]
        for t in types:
            for chunk in split_message(self.build_test_alert(t, direction)):
                await message.answer(chunk)

    async def cmd_signals(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        n = 10
        if command.args:
            with contextlib.suppress(ValueError, IndexError):
                n = int(command.args.split()[0])
        n = max(1, min(n, 50))
        rows = await self.app.storage.recent_signals(n)
        if not rows:
            return await message.answer("Сигналов пока нет.")
        lines = [f"<b>Последние сигналы ({len(rows)})</b> · время локальное"]
        for ts, ex, sym, tf, stype, direction, price, delta, cvd, alerted in rows:
            icon = "🟢" if direction == "bull" else "🔴"
            sent = "" if alerted else " (без алерта)"
            lines.append(
                f"{icon} {_local_dt(ts):%d.%m %H:%M} "
                f"{html.escape(str(ex))} {html.escape(str(sym))} {html.escape(str(tf))} "
                f"{SIGNAL_TITLES.get(stype, stype)} @{_fmt_price(price)} Δ{delta:+.2f}{sent}"
            )
        for chunk in split_message("\n".join(lines)):
            await message.answer(chunk)

    async def cmd_footprint(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        await message.answer(self.app.footprint_text(command.args or ""))

    async def cmd_stats(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        hours = 24.0
        if command.args:
            with contextlib.suppress(ValueError, IndexError):
                hours = float(command.args.split()[0].replace(",", "."))
        hours = max(0.1, min(hours, 720.0))
        await message.answer(await self.app.stats_text(hours))

    async def cmd_pause(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        self.app.alerts.paused = True
        await message.answer("⏸ Алерты поставлены на паузу (сигналы продолжают сохраняться в БД).")

    async def cmd_resume(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        self.app.alerts.paused = False
        await message.answer("▶️ Алерты возобновлены.")

    async def cmd_thresholds(self, message: Message) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        await message.answer(self.s.thresholds_text() + "\n\nИзменить: /set")

    async def cmd_set(self, message: Message, command: CommandObject) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        args = (command.args or "").split()
        if not args:
            return await message.answer(SET_HELP)
        try:
            text = set_param(self.s, args[0], args[1:])
        except ValueError as e:
            return await message.answer(f"⚠️ {html.escape(str(e))}\n\n{SET_HELP}")
        await self.app.save_overrides()
        if args[0].lower() in ("top", "buffer", "minvol", "reset"):
            self.app.universe.refresh_event.set()  # пересчитать состав монет сразу
        await message.answer("✅ " + html.escape(text))

    async def _mute(self, message: Message, command: CommandObject, mute: bool) -> None:
        if not self._allowed(message):
            return await self._deny(message)
        arg = (command.args or "").strip()
        names = TYPE_NAMES_HELP
        if not arg:
            muted = ", ".join(SIGNAL_TITLES.get(t, t) for t in sorted(self.s.muted_types)) or "нет"
            verb = "/mute" if mute else "/unmute"
            return await message.answer(f"Использование: <code>{verb} absorption</code>\nТипы: {names}\nСейчас отключены: {muted}")
        t = resolve_signal_type(arg.split()[0])
        if t is None:
            return await message.answer(f"⚠️ Не знаю тип «{html.escape(arg)}». Доступны: {names}")
        if mute:
            self.s.muted_types.add(t)
        else:
            self.s.muted_types.discard(t)
        await self.app.save_overrides()
        title = SIGNAL_TITLES.get(t, t)
        await message.answer(
            f"🔕 «{title}»: алерты отключены (в БД сигналы сохраняются)." if mute else f"🔔 «{title}»: алерты включены."
        )

    async def cmd_mute(self, message: Message, command: CommandObject) -> None:
        await self._mute(message, command, True)

    async def cmd_unmute(self, message: Message, command: CommandObject) -> None:
        await self._mute(message, command, False)

    # --- polling ---
    async def _publish_commands(self) -> None:
        try:
            await self.bot.set_my_commands([BotCommand(command=c, description=d) for c, d in BOT_COMMANDS])
        except Exception as e:
            logger.warning(f"Не удалось обновить меню команд бота: {e!r}")

    async def run_polling(self) -> None:
        if not self.bot or not self.dp:
            return
        delay = 5.0
        await self._publish_commands()
        while True:
            try:
                with contextlib.suppress(Exception):
                    await self.bot.delete_webhook(drop_pending_updates=True)
                logger.info("Telegram: запуск polling")
                await self.dp.start_polling(self.bot, handle_signals=False, close_bot_session=False)
                return
            except Exception as e:
                logger.error(f"Telegram polling упал: {e!r}; повтор через {delay:.0f}с")
                await asyncio.sleep(delay)
                delay = min(delay * 2, 60.0)

    async def close(self) -> None:
        if self.bot is not None:
            with contextlib.suppress(Exception):
                await self.bot.session.close()


@dataclass
class Setup:
    """Идея, ожидающая подтверждения ценой."""
    v: Verdict
    seen: int = 0  # сколько свечей сигнального таймфрейма прошло после сигнала


@dataclass
class ActiveIdea:
    """Отправленная идея: пока она не закончилась, по монете нет новых сигналов (особенно в обратную сторону)."""
    direction: str
    stop: float
    tp1: float
    entry: float
    started_mono: float
    types: tuple[str, ...] = ()


def _word(direction: str) -> str:
    return "LONG" if direction == "bull" else "SHORT"


class AlertService:
    """Сигнал = согласованное мнение нескольких детекторов + подтверждение ценой + никаких противоречий.

    Цепочка: детекторы -> вердикт по монете -> проверка доказательств -> ожидание подтверждения (закрытие свечи за
    триггером) -> отправка -> «идея в работе» до стопа/цели/срока. Пока идея в работе, новые сигналы по монете
    блокируются: SHORT и LONG подряд невозможны. Если за короткое время пришли противоречивые идеи — монета «спорная»."""

    def __init__(self, s: Settings, storage: Storage, notifier: TelegramService, universe: Optional["Universe"] = None, engine: Optional[SignalEngine] = None) -> None:
        self.s = s
        self.engine = engine
        self.storage = storage
        self.notifier = notifier
        self.universe = universe
        self.pending: list[Signal] = []
        self.last_sent: dict[tuple[str, str, str, str], float] = {}
        self.paused = False
        self.on_release: Optional[Any] = None  # колбэк(вердикт) при выпуске подтверждённого сигнала (автоторговля)
        self.detected = 0
        self.alerts_sent = 0
        self.filtered = 0        # ситуаций отсеяно фильтрами (слабые / отключённые типы / мало доказательств)
        self.filtered_rank = 0   # групп сигналов отсеяно: монета уже не в строгом топе роста
        self.setups: dict[str, Setup] = {}
        self.active: dict[str, ActiveIdea] = {}
        self.contested_until: dict[str, float] = {}
        self.ready: list[Verdict] = []
        self.notes: list[str] = []
        self.suppressed = 0      # сигналов заблокировано: идея по монете уже в работе / монета спорная
        self.conflicts = 0       # противоречий (SHORT и LONG почти одновременно)
        self.unconfirmed = 0     # идей, не получивших подтверждения ценой
        self.late = 0            # идей пропущено: подтверждение пришло слишком поздно (вход вдогонку)
        self.perf: dict[str, list[int]] = {}  # тип сигнала -> [идей дошло до цели 1, идей закончилось стопом]
        self.perf_dirty = False
        self.base_ex = "ALL" if s.aggregate_all else s.exchanges[0]
        self.min_tf = min(s.timeframes, key=_tf_seconds)

    def add(self, sigs: list[Signal]) -> None:
        self.pending.extend(sigs)
        self.detected += len(sigs)

    def drain_to_storage(self) -> None:
        """При остановке: сохранить необработанные сигналы без отправки."""
        for sg in self.pending:
            self.storage.add_signal(sg, False)
        self.pending.clear()

    def forget(self, symbol: str) -> None:
        """Монета вышла из набора: её идеи теряют смысл."""
        self.setups.pop(symbol, None)
        self.active.pop(symbol, None)
        self.contested_until.pop(symbol, None)

    # --- доказательства ---
    def _evidence_ok(self, v: Verdict) -> bool:
        kinds = {x.stype for x in v.sits}
        if len(kinds) >= self.s.min_evidence_types:
            return True
        # один тип сигнала допустим, только если он подтверждён и несколькими таймфреймами, и несколькими биржами
        return any(len(x.tfs) >= 2 and len(x.real) >= 2 for x in v.sits) and self.s.min_evidence_types <= 2

    # --- жизненный цикл идеи ---
    def _consider(self, v: Verdict, now: float) -> None:
        sym = v.symbol
        if now < self.contested_until.get(sym, 0.0):
            self.suppressed += 1
            return
        if sym in self.active and self.s.direction_lock:
            self.suppressed += 1  # идея по монете ещё в работе: новая — только когда та закончится
            logger.info(f"{sym}: сигнал {_word(v.direction)} заблокирован — идея {_word(self.active[sym].direction)} ещё в работе")
            return
        pend = self.setups.get(sym)
        if pend is not None and pend.v.direction != v.direction:
            del self.setups[sym]
            self.contested_until[sym] = now + self.s.contested_minutes * 60
            self.conflicts += 1
            logger.info(f"{sym}: противоречие SHORT/LONG — монета спорная на {self.s.contested_minutes:g} мин, сигналов не будет")
            return
        if pend is not None and pend.v.confidence >= v.confidence:
            return
        if self.s.require_confirmation:
            self.setups[sym] = Setup(v)
        else:
            self._release(v, now)

    def _release(self, v: Verdict, now: float) -> None:
        self.ready.append(v)
        if self.on_release is not None:
            try:
                self.on_release(v)
            except Exception:
                logger.exception("Ошибка обработчика сигнала (автоторговля)")
        self.active[v.symbol] = ActiveIdea(v.direction, v.stop, v.targets[0], v.price, now, tuple(sorted({x.stype for x in v.sits})))

    def _rebase(self, v: Verdict, c: Candle) -> Verdict:
        """Подтверждение получено: вход по цене закрытия, стоп прежний (не ближе 0.15%), цели — от нового входа."""
        entry, bear = c.close, v.direction == "bear"
        r = max(abs(v.stop - entry), entry * self.s.min_stop_pct, self.s.stop_atr_mult * _atr(self.engine, v.symbol, v.tf))
        stop = entry + r if bear else entry - r
        sign = -1 if bear else 1
        return dataclasses.replace(v, price=entry, stop=stop, targets=[entry + sign * self.s.tp1_r * r, entry + sign * self.s.tp2_r * r],
                                   trigger=v.trigger, ts=c.close_ts, confirmed=True)

    # --- самообучение: какие типы сигналов реально приводят к цели, а какие к стопу ---
    def _record(self, act: ActiveIdea, win: bool) -> None:
        for t in act.types:
            self.perf.setdefault(t, [0, 0])[0 if win else 1] += 1
        self.perf_dirty = True
        self.apply_mult()

    def apply_mult(self) -> None:
        """Множитель веса типа: 0.5 + доля успехов (со сглаживанием), в пределах 0.6–1.4; работает от 8 завершённых идей на тип."""
        if not self.s.adaptive:
            self.s.type_mult = {}
            return
        mult: dict[str, float] = {}
        for t, (w, l) in self.perf.items():
            if w + l >= 8:
                wr = (w + 2) / (w + l + 4)
                mult[t] = max(0.6, min(1.4, 0.5 + wr))
        self.s.type_mult = mult

    def perf_text(self) -> str:
        if not self.perf:
            return "Итоги идей: пока нет завершённых"
        parts = []
        for t, (w, l) in sorted(self.perf.items()):
            m = self.s.type_mult.get(t)
            parts.append(f"{SIGNAL_TITLES.get(t, t)}: ✅{w} ❌{l}" + (f" (вес ×{m:.2f})" if m else ""))
        return "Итоги идей по типам: " + "; ".join(parts)

    def on_candle(self, c: Candle) -> None:
        """Каждая закрытая свеча базовой серии: подтверждаем ожидающие идеи и ведём отправленные."""
        if c.exchange != self.base_ex:
            return
        sym, now = c.symbol, time.monotonic()
        st = self.setups.get(sym)
        if st is not None and c.tf == st.v.tf and c.open_ts >= st.v.ts:
            st.seen += 1
            v = st.v
            bear = v.direction == "bear"
            if (bear and c.close > v.stop) or (not bear and c.close < v.stop):
                del self.setups[sym]
                self.unconfirmed += 1
            elif (bear and c.close < v.trigger and c.delta <= 0) or (not bear and c.close > v.trigger and c.delta >= 0):
                # подтверждение = закрытие за триггером И поток в ту же сторону (пробой «на пустой дельте» — ловушка)
                del self.setups[sym]
                atr = _atr(self.engine, sym, v.tf)
                if atr > 0 and abs(c.close - v.trigger) > self.s.max_chase_atr * atr:
                    self.late += 1
                    logger.info(f"{sym}: движение {_word(v.direction)} уже ушло далеко от триггера — вход вдогонку не даю")
                elif not self.paused and sym not in self.active:
                    self._release(self._rebase(v, c), now)
            elif st.seen >= self.s.confirm_candles:
                del self.setups[sym]
                self.unconfirmed += 1
                logger.info(f"{sym}: идея {_word(v.direction)} не подтвердилась ценой за {st.seen} свечей — сигнал не отправлен")
        act = self.active.get(sym)
        if act is not None and c.tf == self.min_tf:
            bear = act.direction == "bear"
            if (bear and c.close > act.stop) or (not bear and c.close < act.stop):
                self.notes.append(f"❌ <b>{html.escape(sym)} {_word(act.direction)}</b>: стоп {_fmt_price(act.stop)} пробит — идея отменена")
                self._record(act, False)
                del self.active[sym]
            elif (bear and c.low <= act.tp1) or (not bear and c.high >= act.tp1):
                self.notes.append(f"✅ <b>{html.escape(sym)} {_word(act.direction)}</b>: цель 1 достигнута ({_fmt_price(act.tp1)}) — стоп в безубыток")
                self._record(act, True)
                del self.active[sym]
            elif now - act.started_mono > self.s.signal_ttl_minutes * 60:
                self.notes.append(f"⌛ <b>{html.escape(sym)} {_word(act.direction)}</b>: идея закрыта по времени — жду новую картину")
                del self.active[sym]

    # --- основной цикл ---
    async def flush(self) -> None:
        batch, self.pending = self.pending, []
        considered: set[tuple[str, str, str, str]] = set()
        if batch:
            groups: dict[tuple[str, str, str, str], list[Signal]] = {}
            for sg in batch:
                groups.setdefault((sg.symbol, sg.tf, sg.type, sg.direction), []).append(sg)
            now = time.time()
            dedup_s = self.s.dedup_minutes * 60
            to_send: list[tuple[tuple[str, str, str, str], list[Signal]]] = []
            if not self.paused:
                for key in sorted(groups):
                    if self.universe is not None and not self.universe.is_alertable(key[0]):
                        self.filtered_rank += 1  # монета в зоне наблюдения (ниже топ-N): данные копим, алерт не шлём
                        continue
                    if now - self.last_sent.get(key, 0.0) >= dedup_s:
                        to_send.append((key, groups[key]))
            if to_send:
                sits = build_situations(to_send, self.s.rvol_boost)
                if self.universe is not None:
                    for x in sits:
                        x.rank = self.universe.top.get(x.symbol)
                keep = [x for x in sits if x.stype not in self.s.muted_types and x.score >= self.s.min_strength]
                verdicts = build_verdicts(keep, self.engine, self.s)
                for v in verdicts:
                    v.rank = self.universe.top.get(v.symbol) if self.universe is not None else None
                good = [v for v in verdicts if (not self.s.use_confidence or v.confidence >= self.s.min_confidence) and self._evidence_ok(v)]
                good.sort(key=lambda v: (-v.confidence, v.rank.rank if v.rank else 999, v.symbol))
                self.filtered += (len(sits) - len(keep)) + (len(verdicts) - len(good))
                mono = time.monotonic()
                for v in good:
                    self._consider(v, mono)
                    for k in v.keys:
                        considered.add(k)
                        self.last_sent[k] = now
        if self.paused:
            self.ready.clear()
        ready, self.ready = self.ready, []
        notes, self.notes = self.notes, []
        if ready:
            ready.sort(key=lambda v: (-v.confidence, v.symbol))
            ok = await self.notifier.send(render_verdicts(ready))
            if ok:
                self.alerts_sent += 1
            else:
                self.ready = ready + self.ready  # не доставлено — повторим на следующем цикле
        if notes and not self.paused:
            await self.notifier.send("\n".join(notes))
        for sg in batch:
            self.storage.add_signal(sg, (sg.symbol, sg.tf, sg.type, sg.direction) in considered)



# =============================================================================
# 7b. АВТОТОРГОВЛЯ BYBIT (USDT-перпетуалы, приватный REST v5)
# =============================================================================

BYBIT_BASES = {
    "live": ["https://api.bybit.com", "https://api.bytick.com"],
    "testnet": ["https://api-testnet.bybit.com"],
}
BYBIT_HINTS = {
    10001: "Ошибка параметров. Если на аккаунте включён Hedge-режим позиций — переключите USDT-перпетуалы на One-Way.",
    10002: "Расхождение часов с биржей (бот уже пробовал подстроиться).",
    10003: "Неверный API Key (или ключ от другой сети: testnet и live — разные аккаунты и ключи).",
    10004: "Неверная подпись: проверьте API Secret.",
    10005: "У ключа нет прав: включите Contract/Derivatives → Orders & Positions.",
    10006: "Лимит запросов Bybit — повторится позже.",
    10010: "IP не в белом списке ключа: добавьте IP этого компьютера в настройках ключа на Bybit.",
    10024: "Bybit ограничил доступ для региона/аккаунта.",
    110007: "Не хватает средств на аккаунте.",
    110012: "Не хватает средств на маржу.",
    110017: "Позиция уже закрыта.",
    110072: "Дубликат ордера.",
    170131: "Не хватает средств на аккаунте.",
}
TRADE_PARAMS = {
    # имя в меню: (поле, тип, мин, макс, название)
    "size": ("size_usdt", float, 1.0, 1_000_000.0, "Объём позиции, USDT"),
    "lev": ("leverage", int, 1, 100, "Плечо"),
    "sl": ("sl_pct", float, 0.1, 50.0, "Стоп, %"),
    "tp": ("tp_pct", float, 0.1, 100.0, "Тейк, %"),
    "takeusd": ("take_usdt", float, 0.0, 1_000_000.0, "Закрывать при прибыли, USDT (0 = выкл.)"),
    "hold": ("max_hold_h", float, 0.0, 720.0, "Макс. время в позиции, часов (0 = выкл.)"),
    "trail": ("trail_pct", float, 0.0, 20.0, "Трейлинг-стоп, % от пика (0 = выкл.)"),
    "fbrr": ("fallback_rr", float, 0.5, 3.0, "R:R при ограниченном потенциале (1 = 1:1)"),
    "retmin": ("retest_minutes", int, 5, 180, "Ждать вход/подтверждение, минут"),
    "eq": ("entry_q", int, 1, 10, "Мин. оценка точки входа (0–10)"),
    "minto": ("min_turnover_m", float, 0.0, 10000.0, "Мин. оборот монеты за 24 ч на Bybit, млн USDT (0 = выкл.)"),
    "eblock": ("edge_block", int, 1, 5, "Блок по позиционированию при оценке −N"),
    "rr": ("min_rr", float, 1.0, 5.0, "Мин. R:R (прибыль/риск)"),
    "maxsl": ("max_sl_pct", float, 0.5, 30.0, "Макс. расстояние стопа, %"),
    "streak": ("max_losses_row", int, 0, 20, "Выключить после N стопов подряд (0 = не выключать)"),
    "befrac": ("be_pct", float, 10.0, 95.0, "Порог безубытка, % пути к тейку"),
    "beoff": ("be_offset_pct", float, 0.0, 2.0, "Запас стопа над входом, %"),
    "max": ("max_positions", int, 1, 20, "Макс. открытых позиций"),
    "maxloss": ("max_daily_loss", float, 0.0, 1_000_000.0, "Дневной лимит убытка, USDT (0 = выкл.)"),
    "conf": ("min_conf", int, 50, 99, "Мин. уверенность сигнала, %"),
}
TRADE_ENUMS = {
    "dir": ("direction", ("both", "long", "short")),
    "levels": ("levels", ("analysis", "fixed")),
    "entry": ("entry_mode", ("confirm", "retest", "market")),
    "env": ("env", ("testnet", "live")),
}
TRADE_PRESETS = {
    "size": (10, 25, 50, 100, 250),
    "lev": (1, 3, 5, 10, 20),
    "sl": (0.8, 1, 1.5, 2, 3),
    "tp": (1, 1.5, 2, 3, 5),
    "rr": (1.2, 1.5, 2, 2.5, 3),
    "retmin": (10, 20, 30, 60),
    "eq": (3, 4, 5, 6, 7),
    "minto": (0, 5, 10, 20, 50),
    "eblock": (1, 2, 3, 4),
    "fbrr": (0.8, 1, 1.2, 1.5),
    "takeusd": (0, 1, 2, 5, 10, 25),
    "hold": (0, 2, 4, 8, 24),
    "trail": (0, 0.5, 1, 1.5, 2),
    "maxsl": (2, 3, 4, 6, 10),
    "streak": (0, 2, 3, 5),
    "befrac": (30, 50, 70, 90),
    "max": (1, 2, 3, 5, 10),
    "maxloss": (0, 20, 50, 100, 200),
    "conf": (60, 70, 75, 80, 90),
}


TRADE_PROFILES = {
    # имя: (подпись, мин. уверенность входа, мин. R:R, уверенность вердикта в алертах, мин. разных детекторов)
    # + порог блокировки по позиционированию (−N) и учитывать ли стены стакана как блок
    "strict": ("🛡 Строгий — редко, но надёжнее", 80, 2.0, 75, 2, 2, True),
    "balanced": ("⚖️ Баланс", 75, 1.5, 65, 2, 2, True),
    "active": ("⚡ Активный — чаще сделки, больше риска", 65, 1.2, 60, 1, 3, False),
}


class TradeError(Exception):
    def __init__(self, msg: str, code: Optional[int] = None) -> None:
        super().__init__(msg)
        self.code = code


@dataclass
class TradeConfig:
    enabled: bool = False          # автоторговля включена (по умолчанию ВЫКЛ)
    env: str = "testnet"           # testnet | live
    size_usdt: float = 20.0        # номинал позиции в USDT (фиксированный объём)
    leverage: int = 5
    lev_max: bool = False          # всегда брать максимально возможное плечо инструмента
    single: bool = False           # одновременно только одна открытая сделка
    sl_pct: float = 1.5            # стоп, % от цены входа
    tp_pct: float = 2.0            # тейк, % от цены входа
    levels: str = "analysis"       # analysis — индивидуальный план по структуре рынка; fixed — фиксированные %
    tp_n: int = 1                  # (устарело)
    min_rr: float = 1.5            # минимальное соотношение прибыль/риск; иначе сделка пропускается
    max_sl_pct: float = 6.0        # дальше этого стоп не ставим — сделка пропускается
    trend_filter: bool = True      # не торговать против одновременного тренда 1ч и 4ч
    profile: str = "balanced"     # профиль активности (см. TRADE_PROFILES)
    take_usdt: float = 0.0         # закрыть позицию, когда нереализованная прибыль >= N USDT (0 — выкл.)
    max_hold_h: float = 0.0        # закрыть позицию, если она висит дольше N часов (0 — выкл.)
    trail_pct: float = 0.0         # трейлинг-стоп: расстояние от пика, % (0 — выкл.)
    coinalyze: bool = True         # агрегированные данные Coinalyze (фандинг/OI/ликвидации/L-S по биржам) в оценке позиционирования
    rr_fallback: bool = True       # если потенциала на R:R не хватает — не пропускать, а войти со сжатым R:R
    fallback_rr: float = 1.0       # соотношение прибыль/риск в таком случае (1.0 = стоп и тейк на одинаковом расстоянии)
    min_turnover_m: float = 10.0   # не торгуем монеты с оборотом на Bybit ниже (млн USDT за 24 ч): проскальзывание и манипуляции
    entry_q: int = 5               # мин. оценка момента входа по 5m-свечам и объёму (режим confirm)
    entry_mode: str = "confirm"     # retest — лимитный вход на откате (лучше цена); market — рынком сразу после сигнала
    retest_minutes: int = 30       # сколько ждать исполнения лимитки, потом отмена
    edge_block: int = 2            # блокировать сделку, если оценка позиционирования <= -N
    binance_data: bool = True      # топ-трейдеры Binance (L/S по позициям) как подтверждение/против
    book_ws: bool = True           # учитывать живой стакан (RPI, динамика, снятие стен) и ликвидации в подтверждении входа
    wall_block: bool = True        # плотная стена в стакане на пути блокирует/сжимает сделку
    edge_filter: bool = True       # фильтр позиционирования (фандинг, OI, BTC)
    max_losses_row: int = 3        # после N стопов подряд автоторговля выключается (0 — не выключать)
    be: bool = True                # перенос стопа в безубыток
    be_pct: float = 50.0           # когда цена прошла столько % пути до тейка
    be_offset_pct: float = 0.12    # стоп переносится на вход ± этот запас (покрывает комиссии)
    max_positions: int = 3
    max_daily_loss: float = 0.0    # 0 — без лимита
    min_conf: int = 75
    direction: str = "both"        # both | long | short


def quant(x: float, step: float, mode: str = ROUND_DOWN) -> Decimal:
    """Округление до шага биржи без ошибок плавающей точки."""
    d = Decimal(str(x))
    st = Decimal(str(step))
    if st <= 0:
        return d
    return (d / st).to_integral_value(rounding=mode) * st


def dnum(d: Decimal) -> str:
    return format(d.normalize(), "f")


def calc_levels(buy: bool, last: float, c: TradeConfig, v: Any, tick: float) -> tuple[Decimal, Decimal, str]:
    """Стоп и тейк: фиксированные % либо уровни сигнала (с проверкой разумности). Возвращает (sl, tp, режим)."""
    d = 1 if buy else -1
    sl, tp, mode = last * (1 - d * c.sl_pct / 100), last * (1 + d * c.tp_pct / 100), "fixed"
    if c.levels == "signal" and v is not None:
        try:
            s2, t2 = float(v.stop), float(v.targets[max(0, min(c.tp_n, len(v.targets)) - 1)])
            risk = abs(last - s2) / last
            if d * (last - s2) > 0 and d * (t2 - last) > 0 and 0.002 <= risk <= 0.10:
                sl, tp, mode = s2, t2, "signal"
        except (TypeError, ValueError, IndexError, AttributeError):
            pass
    return quant(sl, tick, ROUND_HALF_UP), quant(tp, tick, ROUND_HALF_UP), mode


# --- анализ потенциала движения: уровни из структуры рынка (старшие таймфреймы) ---
Bars = list  # список (high, low, close), от старых к новым


def _ema_last(vals: list[float], n: int) -> float:
    if not vals:
        return 0.0
    k, e = 2 / (n + 1), vals[0]
    for x in vals[1:]:
        e += k * (x - e)
    return e


def _atr_bars(bars: Bars, n: int = 14) -> float:
    trs = [max(h - l, abs(h - bars[i][2]), abs(l - bars[i][2])) for i, (h, l, _c) in enumerate(bars[1:])]
    trs = trs[-n:]
    return sum(trs) / len(trs) if trs else 0.0


def _pivots(bars: Bars, k: int) -> tuple[list[float], list[float]]:
    """Свинг-максимумы и минимумы: экстремум среди k свечей слева и справа."""
    hi, lo = [], []
    for i in range(k, len(bars) - k):
        win = bars[i - k:i + k + 1]
        if bars[i][0] >= max(b[0] for b in win):
            hi.append(bars[i][0])
        if bars[i][1] <= min(b[1] for b in win):
            lo.append(bars[i][1])
    return hi, lo


def _cluster(levels: list[tuple[float, float]], tol: float) -> list[tuple[float, float]]:
    """Сливает близкие уровни: (цена, сила). Сила = сумма весов касаний."""
    out: list[list[float]] = []  # [сумма цена*вес, сумма весов]
    for p, w in sorted(levels):
        if out and p - out[-1][0] / out[-1][1] <= tol:
            out[-1][0] += p * w
            out[-1][1] += w
        else:
            out.append([p * w, w])
    return [(pw / w, w) for pw, w in out]


def entry_quality(buy: bool, rows: list[tuple]) -> tuple[int, bool, list[str]]:
    """Оценка момента входа по 5-минутным свечам (o,h,l,c,v; последняя — формирующаяся). Возвращает (балл 0..10, жёсткий запрет, причины).
    Ловит ситуацию «вошли против цены, которая прямо сейчас разворачивается»: сильная свеча с объёмом против сделки = запрет."""
    if len(rows) < 30:
        return 5, False, ["мало 5m-данных — оценка нейтральная"]
    d = 1 if buy else -1
    cl, cur = rows[:-1], rows[-1]
    trs = [max(r[1] - r[2], abs(r[1] - q[3]), abs(r[2] - q[3])) for q, r in zip(cl[-15:-1], cl[-14:])]
    atr = max(sum(trs) / len(trs), cur[3] * 1e-5)
    vols = [r[4] for r in cl[-23:-3]]
    avgv = max(sum(vols) / len(vols), 1e-12)
    last, prev = cl[-1], cl[-2]
    rng = max(last[1] - last[2], 1e-12)
    body = (last[3] - last[0]) * d
    score, hard, notes = 0, False, []
    if body > 0 and (last[3] - prev[3]) * d > 0:
        score += 2
        notes.append("последняя свеча в сторону сделки")
    elif body < 0 and -body > 0.8 * atr and last[4] > 1.3 * avgv:
        hard = True
        score -= 3
        notes.append("сильная свеча с объёмом ПРОТИВ сделки — идёт разворот")
    if ((last[3] - last[2]) if buy else (last[1] - last[3])) / rng >= 0.6:
        score += 1
    last3 = cl[-3:]
    mv = sum(r[4] for r in last3) / 3
    if len(last[:]) > 5:  # есть реальная дельта (taker-buy объём): дельта свечи = 2·buy − total
        dl = lambda r: 2 * r[5] - r[4]  # noqa: E731
        ratio = sum(d * dl(r) for r in last3) / max(sum(r[4] for r in last3), 1e-12)
        if ratio >= 0.1 and mv > avgv:
            score += 2
            notes.append(f"агрессивные {'покупки' if buy else 'продажи'} по дельте ({ratio * 100:+.0f}% объёма)")
        elif ratio <= -0.1 and mv > 1.1 * avgv:
            score -= 2
            notes.append(f"дельта против сделки ({ratio * 100:+.0f}% объёма)")
        c12 = cl[-12:]
        cvd = sum(d * dl(r) for r in c12) / max(sum(r[4] for r in c12), 1e-12)
        if cvd >= 0.05:
            score += 1
            notes.append(f"CVD за час в сторону сделки ({cvd * 100:+.0f}%)")
        elif cvd <= -0.05:
            score -= 1
            notes.append(f"CVD за час против сделки ({cvd * 100:+.0f}%)")
    else:
        signed = sum(d * (1 if r[3] >= r[0] else -1) * r[4] for r in last3)
        if signed > 0 and mv > 1.1 * avgv:
            score += 2
            notes.append("объём на стороне сделки")
        elif signed < 0 and mv > 1.3 * avgv:
            score -= 2
            notes.append("объём против сделки")
    ema = _ema_last([r[3] for r in rows[-60:]], 20)
    if (cur[3] - ema) * d > 0:
        score += 1
        if any(((r[2] <= ema * 1.001) if buy else (r[1] >= ema * 0.999)) for r in cl[-6:]):
            score += 1
            notes.append("откат к средней выкуплен" if buy else "отскок к средней продан")
    hist, recent = cl[-32:-8], cl[-8:]
    if buy:
        lv = min(r[2] for r in hist)
        if min(r[2] for r in recent) < lv and last[3] > lv:
            score += 2
            notes.append("снята ликвидность под лоем, цена вернулась")
    else:
        lv = max(r[1] for r in hist)
        if max(r[1] for r in recent) > lv and last[3] < lv:
            score += 2
            notes.append("снята ликвидность над хаем, цена вернулась")
    dist = (cur[3] - ema) * d / atr
    if dist > 3:
        score -= 2
        notes.append(f"цена растянута ({dist:.1f} ATR от средней)")
    elif dist <= 1.5:
        score += 1
    wick = ((min(last[0], last[3]) - last[2]) if buy else (last[1] - max(last[0], last[3]))) / rng
    if wick >= 0.5:
        score += 1
        notes.append("отбой от уровня тенью")
    return max(0, min(10, score)), hard, notes


@dataclass
class Plan:
    ok: bool
    why: str = ""
    sl_f: float = 0.0       # расстояние до стопа, доля цены
    tp_f: float = 0.0       # расстояние до тейка, доля цены
    rr: float = 0.0
    sl_note: str = ""
    tp_note: str = ""
    trend: str = ""
    edge: float = 0.0
    edge_note: str = ""
    atr_f: float = 0.0      # ATR 1ч как доля цены (для защиты от входа вдогонку)
    ext: float = 0.0        # насколько цена уже ушла от средней 1ч в сторону сделки, в ATR (для глубины отката)
    fallback: bool = False  # потенциала мало — вход со сжатым R:R (стоп/тейк примерно 1:1)


def c_rr(c: "TradeConfig") -> float:
    return c.min_rr


def book_analysis(buy: bool, p0: float, bids: list[tuple[float, float]], asks: list[tuple[float, float]], tp: float) -> tuple[Optional[float], Optional[tuple[float, float]]]:
    """Стакан: (перекос спроса/предложения в ±1% от цены, ближайшая «стена» на пути к цели: (цена, $)).
    Стена — уровень, где лимитных ордеров в разы больше типичного (≥8× медианы и ≥ $20k): цена в неё упирается или её выносят."""
    if p0 <= 0 or not bids or not asks:
        return None, None
    near = lambda side: [(p, p * q) for p, q in side if abs(p / p0 - 1) <= 0.01]  # noqa: E731
    b, a = sum(x[1] for x in near(bids)), sum(x[1] for x in near(asks))
    imb = (b - a) / (b + a) if (b + a) > 0 else None
    path_side = asks if buy else bids
    usd = sorted(p * q for p, q in path_side)
    med = usd[len(usd) // 2] if usd else 0.0
    wall: Optional[tuple[float, float]] = None
    for p, q in sorted(path_side, key=lambda x: x[0] if buy else -x[0]):
        inside = (p0 < p <= tp) if buy else (tp <= p < p0)
        if inside and p * q >= max(8 * med, 20_000):
            wall = (p, p * q)
            break
    return imb, wall


def edge_score(buy: bool, funding: Optional[float], oi: list[float], closes: list[float], btc: list[float], is_btc: bool = False,
               imb: Optional[float] = None, liq: Optional[tuple[float, float]] = None, liq_thr: float = 0.0, ls: Optional[float] = None,
               top: Optional[float] = None) -> tuple[float, list[str]]:
    """Позиционирование рынка деривативов — то, чего нет на обычном графике:
    фандинг (на чьей стороне толпа), открытый интерес (на новых деньгах идёт движение или на закрытии позиций),
    режим BTC. Оценка >0 — позиционирование за сделку, <0 — против. oi — от новых к старым (шаг 1ч), closes/btc — от старых к новым."""
    d = 1 if buy else -1
    sc, notes = 0.0, []
    if funding is not None:
        f = funding * 100 * d  # >0: толпа на нашей стороне (её выносят), <0: толпа против нас (топливо для выноса в нашу сторону)
        if f >= 0.05:
            sc -= 2; notes.append(f"толпа уже на этой стороне (фандинг {funding * 100:+.3f}%) — риск выноса")
        elif f >= 0.03:
            sc -= 1; notes.append(f"перегрев на этой стороне (фандинг {funding * 100:+.3f}%)")
        elif f <= -0.05:
            sc += 2; notes.append(f"толпа против нас (фандинг {funding * 100:+.3f}%) — топливо для сквиза")
        elif f <= -0.03:
            sc += 1; notes.append(f"крен толпы против нас (фандинг {funding * 100:+.3f}%)")
    if len(oi) >= 7 and len(closes) >= 7 and oi[6] > 0 and closes[-7] > 0:
        oi_ch, move = oi[0] / oi[6] - 1, (closes[-1] / closes[-7] - 1) * d
        if move >= 0.005 and oi_ch >= 0.03:
            sc += 1; notes.append(f"движение на новых деньгах (OI {oi_ch * 100:+.1f}% за 6ч)")
        elif move >= 0.005 and oi_ch <= -0.03:
            sc -= 1; notes.append(f"движение на закрытии чужих позиций (OI {oi_ch * 100:+.1f}%) — слабое")
        elif move <= -0.005 and oi_ch >= 0.03:
            sc -= 1; notes.append(f"против нас набирают позиции (OI {oi_ch * 100:+.1f}%)")
    if len(btc) >= 5 and not is_btc and btc[-5] > 0:
        bc = (btc[-1] / btc[-5] - 1) * d
        if bc <= -0.015:
            sc -= 2; notes.append(f"BTC идёт против сделки ({bc * 100:+.1f}% за 4ч)")
    if ls is not None and ls > 0:
        crowd = ls if buy else 1 / ls  # >1 — толпа (по числу аккаунтов) на нашей стороне
        side = "в лонгах" if buy else "в шортах"
        if crowd >= 3.0:
            sc -= 2; notes.append(f"толпа сильно {side} (L/S {ls:.2f}) — контр-сигнал")
        elif crowd >= 2.0:
            sc -= 1; notes.append(f"крен толпы {side} (L/S {ls:.2f})")
        elif crowd <= 1 / 3:
            sc += 2; notes.append(f"толпа сильно против нас (L/S {ls:.2f}) — топливо")
        elif crowd <= 0.5:
            sc += 1; notes.append(f"крен толпы против нас (L/S {ls:.2f})")
    if top is not None and top > 0:  # топ-аккаунты Binance по ПОЗИЦИЯМ (не по числу аккаунтов): крупные деньги — идём с ними
        own = top if buy else 1 / top
        if own >= 1.6:
            sc += 1; notes.append(f"топ-трейдеры Binance в нашу сторону (L/S по позициям {top:.2f})")
        elif own <= 0.625:
            sc -= 1; notes.append(f"топ-трейдеры Binance против сделки (L/S по позициям {top:.2f})")
    if imb is not None:
        if imb * d >= 0.3:
            sc += 1; notes.append(f"стакан за нас (перекос {imb * d * 100:+.0f}%)")
        elif imb * d <= -0.3:
            sc -= 1; notes.append(f"стакан против нас (перекос {imb * d * 100:+.0f}%)")
    if liq and liq_thr > 0:
        long_liq, short_liq = liq  # $ ликвидированных лонгов (вынужденные продажи) и шортов (вынужденные покупки)
        ours_forced, other_forced = (long_liq, short_liq) if buy else (short_liq, long_liq)
        if ours_forced >= liq_thr:
            sc += 1; notes.append(f"только что выбили {'лонги' if buy else 'шорты'} на {_fmt_usd(ours_forced)} — вынужденные продажи отыграны")
        elif other_forced >= liq_thr:
            sc -= 1; notes.append(f"каскад ликвидаций {'шортов' if buy else 'лонгов'} на {_fmt_usd(other_forced)} уже прошёл — входить вдогонку поздно")
    return sc, notes


def plan_trade(buy: bool, p0: float, k15: Bars, k1h: Bars, k4h: Bars, c: "TradeConfig") -> Plan:
    """Индивидуальный план сделки по структуре рынка:
    стоп — за ближайшей значимой опорой (свинг на 1ч/4ч) с запасом от шума (ATR), тейк — перед ближайшим сопротивлением,
    до которого цена реально может дойти; если потенциала до сопротивления не хватает на заданный R:R — сделка пропускается.
    Шорт считается зеркально (все цены меняют знак)."""
    if len(k1h) < 60 or p0 <= 0:
        return Plan(False, "мало истории по монете (нужно ≥60 часовых свечей)")
    if not buy:  # зеркало: шорт = лонг на отражённых ценах
        mir = lambda bars: [(-l, -h, -cl) for h, l, cl in bars]  # noqa: E731
        k15, k1h, k4h, p0 = mir(k15), mir(k1h), mir(k4h), -p0
    ap = abs(p0)
    atr = _atr_bars(k1h)
    if atr <= 0 or atr / ap < 0.0015:
        return Plan(False, "рынок «мёртвый»: волатильность слишком мала")
    # --- тренд старших ТФ (в зеркале «вверх» всегда значит «по направлению сделки») ---
    c1, c4 = [b[2] for b in k1h], [b[2] for b in k4h]
    up1 = _ema_last(c1, 20) > _ema_last(c1, 50) and p0 > _ema_last(c1, 50)
    dn1 = _ema_last(c1, 20) < _ema_last(c1, 50) and p0 < _ema_last(c1, 50)
    up4 = len(c4) >= 30 and _ema_last(c4, 20) > _ema_last(c4, 50) and p0 > _ema_last(c4, 20)
    dn4 = len(c4) >= 30 and _ema_last(c4, 20) < _ema_last(c4, 50) and p0 < _ema_last(c4, 20)
    trend = "по тренду" if (up1 or up4) and not (dn1 and dn4) else "против тренда" if (dn1 and dn4) else "флэт"
    ext = (p0 - _ema_last(c1, 20)) / atr  # >0 — цена уже убежала в сторону сделки (в зеркале это и для шорта)
    if ext > 3.5:
        return Plan(False, f"цена перерастянута ({ext:.1f} ATR от средней) — высок риск отката против входа", trend=trend)
    if c.trend_filter and dn1 and dn4:
        return Plan(False, "против тренда: 1ч и 4ч идут в обратную сторону", trend=trend)
    # --- уровни ---
    lv: list[tuple[float, float]] = []
    for bars, k, w in ((k1h, 3, 1.0), (k4h, 2, 2.0)):
        hi, lo = _pivots(bars[:-1], k)  # последняя свеча ещё формируется
        lv += [(x, w) for x in hi + lo]
    day = k1h[-25:-1]
    lv += [(max(b[0] for b in day), 1.5), (min(b[1] for b in day), 1.5)]
    if k4h:
        lv += [(max(b[0] for b in k4h), 2.0), (min(b[1] for b in k4h), 2.0)]
    levels = _cluster(lv, 0.3 * atr)
    sup = sorted([x for x in levels if p0 - x[0] >= 0.6 * atr], key=lambda x: -x[0])   # ближайшая опора — первая
    res = sorted([x for x in levels if x[0] - p0 >= 0.5 * atr], key=lambda x: x[0])    # ближайшее сопротивление — первое
    # --- стоп: за опорой ---
    if sup and p0 - sup[0][0] <= 3.0 * atr:
        stop, sl_note = sup[0][0] - 0.25 * atr, "за ближайшей опорой"
    else:
        stop, sl_note = p0 - 1.5 * atr, "по ATR (ближайшая опора далеко)"
    risk = p0 - stop
    if risk / ap * 100 > c.max_sl_pct:
        return Plan(False, f"стоп слишком далеко ({risk / ap * 100:.1f}% > {c.max_sl_pct:g}%)", trend=trend)
    def squeezed(reward: float, why: str, note: str) -> Plan:
        """Потенциала на нужный R:R нет: входим всё равно, но стоп сжимаем до расстояния reward / fallback_rr (не шире структурного)."""
        if not c.rr_fallback:
            return Plan(False, why, trend=trend)
        sl_dist = min(risk, reward / c.fallback_rr)
        if reward <= 0 or sl_dist < 0.6 * atr:
            return Plan(False, why + " (стоп под R:R получился бы тоньше рыночного шума)", trend=trend)
        return Plan(True, atr_f=atr / ap, sl_f=sl_dist / ap, tp_f=reward / ap, rr=reward / sl_dist, sl_note="сжат под R:R", tp_note=note, trend=trend, fallback=True, ext=ext)

    # --- тейк: до сопротивления ---
    tp: Optional[float] = None
    tp_note = ""
    for lvl, strength in res:
        if lvl - p0 > 8 * atr:
            break
        cand = lvl - 0.1 * atr
        rr = (cand - p0) / risk
        if rr >= c.min_rr:
            tp, tp_note = cand, f"перед сопротивлением {_fmt_price(abs(lvl))}"
            break
        if strength >= 3:
            return squeezed(cand - p0, f"до сильного сопротивления {_fmt_price(abs(lvl))} всего {(lvl - p0) / ap * 100:.1f}% — R:R {rr:.1f} < {c.min_rr:g}",
                            f"перед сильным уровнем {_fmt_price(abs(lvl))}, потенциал ограничен")
    if tp is None:
        reach = [x for x in res if x[0] - p0 <= 8 * atr]
        if reach:
            lvl = reach[-1][0]
            near = reach[0][0]
            return squeezed(near - 0.1 * atr - p0, f"потенциала не хватает: ближайшие сопротивления упираются в {_fmt_price(abs(lvl))} ({(lvl - p0) / ap * 100:.1f}%), нужно R:R ≥ {c.min_rr:g}",
                            f"перед ближайшим уровнем {_fmt_price(abs(near))}, потенциал ограничен")
        if c.min_rr * risk > 6 * atr:
            return squeezed(min(6 * atr, risk * c.fallback_rr), "цель по ATR слишком далека для заданного R:R", "цель по ATR, потенциал ограничен")
        tp, tp_note = p0 + c.min_rr * risk, "сопротивлений рядом нет — цель по R:R"
    return Plan(True, ext=ext, atr_f=atr / ap, sl_f=risk / ap, tp_f=(tp - p0) / ap, rr=(tp - p0) / risk, sl_note=sl_note, tp_note=tp_note, trend=trend)


class LiquidationFeed:
    """Публичный поток ликвидаций Bybit (allLiquidation): кто и на сколько принудительно закрыт. Окно — последние 10 минут.
    Если поток недоступен или формат изменился, данных просто нет — фильтры остаются нейтральными."""

    WINDOW = 600.0

    def __init__(self, symbols_fn: Any) -> None:
        self.symbols_fn = symbols_fn
        self.events: dict[str, deque] = defaultdict(deque)  # символ -> (monotonic, 'long'|'short', usd)
        self.subscribed: set[str] = set()
        self.connected = False
        self.count = 0
        self.count_bn = 0

    def on_message(self, raw: Any) -> None:
        try:
            msg = orjson.loads(raw)
        except Exception:
            return
        if not isinstance(msg, dict) or not str(msg.get("topic", "")).startswith("allLiquidation"):
            return
        data = msg.get("data") or []
        for it in data if isinstance(data, list) else [data]:
            try:
                sym, side = it["s"], it["S"]
                usd = float(it["v"]) * float(it["p"])
            except (KeyError, TypeError, ValueError):
                continue
            # S — сторона ликвидированной позиции: Buy = лонг выбит (биржа принудительно продаёт)
            self.events[sym].append((time.monotonic(), "long" if side == "Buy" else "short", usd))
            self.count += 1

    def summary(self, sym: str, window: Optional[float] = None) -> tuple[float, float]:
        now, dq = time.monotonic(), self.events.get(sym)
        if not dq:
            return 0.0, 0.0
        while dq and now - dq[0][0] > self.WINDOW:
            dq.popleft()
        w = window or self.WINDOW
        return sum(u for t, k, u in dq if k == "long" and now - t <= w), sum(u for t, k, u in dq if k == "short" and now - t <= w)

    def on_binance(self, raw: Any) -> None:
        """Ликвидации Binance (!forceOrder@arr): o.S = SELL — принудительно продают лонг. Добавляются в те же окна, что и Bybit."""
        try:
            msg = orjson.loads(raw)
        except Exception:
            return
        data = msg.get("data", msg) if isinstance(msg, dict) else None
        o = data.get("o") if isinstance(data, dict) else None
        if not isinstance(o, dict):
            return
        try:
            usd = float(o["q"]) * float(o.get("ap") or o["p"])
            sym, side = o["s"], str(o["S"]).upper()
        except (KeyError, TypeError, ValueError):
            return
        self.events[sym].append((time.monotonic(), "long" if side == "SELL" else "short", usd))
        self.count += 1
        self.count_bn += 1

    async def run_binance(self) -> None:
        delay, fails = 2.0, 0
        while True:
            try:
                async with websockets.connect("wss://fstream.binance.com/market/stream", ping_interval=20, ping_timeout=45, max_size=None,
                                              open_timeout=30, family=socket.AF_INET, close_timeout=5) as ws:
                    await ws.send(orjson.dumps({"method": "SUBSCRIBE", "params": ["!forceOrder@arr"], "id": 1}).decode())
                    fails, delay = 0, 2.0
                    logger.info("Поток ликвидаций Binance подключён")
                    while True:
                        self.on_binance(await ws.recv())
            except asyncio.CancelledError:
                raise
            except Exception as e:
                fails += 1
                if fails in (1, 5) or fails % 20 == 0:
                    logger.warning(f"Поток ликвидаций Binance: {e!r} (повтор через {delay:.0f}с) — считаю только ликвидации Bybit")
            await asyncio.sleep(delay)
            delay = min(60.0, delay * 1.7)

    async def run(self) -> None:
        delay = 2.0
        urls = ["wss://stream.bybit.com/v5/public/linear", "wss://stream.bytick.com/v5/public/linear"]
        fails = 0
        while True:
            try:
                async with websockets.connect(urls[fails % len(urls)], ping_interval=20, ping_timeout=45, max_size=None, open_timeout=30,
                                              family=socket.AF_INET, close_timeout=5) as ws:
                    self.connected, self.subscribed, fails, delay = True, set(), 0, 2.0
                    logger.info("Поток ликвидаций Bybit подключён")
                    last_sync = 0.0
                    while True:
                        if time.monotonic() - last_sync > 20:
                            last_sync = time.monotonic()
                            want = {x for x in self.symbols_fn() if x}
                            add, drop = sorted(want - self.subscribed), sorted(self.subscribed - want)
                            for i in range(0, len(add), 10):
                                await ws.send(orjson.dumps({"op": "subscribe", "args": [f"allLiquidation.{x}" for x in add[i:i + 10]]}).decode())
                            for i in range(0, len(drop), 10):
                                await ws.send(orjson.dumps({"op": "unsubscribe", "args": [f"allLiquidation.{x}" for x in drop[i:i + 10]]}).decode())
                            self.subscribed = want
                        try:
                            raw = await asyncio.wait_for(ws.recv(), timeout=5)
                        except asyncio.TimeoutError:
                            continue
                        self.on_message(raw)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                fails += 1
                if fails in (1, 5) or fails % 20 == 0:
                    logger.warning(f"Поток ликвидаций Bybit: {e!r} (повтор через {delay:.0f}с) — фильтр ликвидаций пока нейтральный")
            finally:
                self.connected = False
            await asyncio.sleep(delay)
            delay = min(60.0, delay * 1.7)


class BookFeed:
    """Живой стакан Bybit по топу роста: orderbook.50 (обычный) + orderbook.rpi (с Retail Price Improvement: в массивах b/a три элемента —
    цена, обычный объём, RPI-объём). Считает перекос спроса/предложения и его динамику, перекос RPI-ликвидности маркет-мейкеров
    и «снятие стен» (крупная заявка стояла и исчезла, не будучи съеденной). Нет данных — всё нейтрально."""

    WINDOW = 120.0

    def __init__(self, symbols_fn: Any) -> None:
        self.symbols_fn = symbols_fn
        self.std: dict[str, dict[str, dict[float, float]]] = {}
        self.rpi: dict[str, dict[str, dict[float, float]]] = {}  # цена -> RPI-объём
        self.hist: dict[str, deque] = defaultdict(deque)          # (monotonic, imb)
        self.walls: dict[tuple[str, str], dict[float, tuple[float, float]]] = {}
        self.pulls: dict[str, deque] = defaultdict(deque)         # (monotonic, side, price, usd)
        self.t_last: dict[str, float] = {}
        self.t_sample: dict[str, float] = {}
        self.subscribed: set[str] = set()
        self.connected = False
        self.count = 0

    def on_message(self, raw: Any) -> None:
        try:
            msg = orjson.loads(raw)
        except Exception:
            return
        if not isinstance(msg, dict):
            return
        topic = str(msg.get("topic", ""))
        kind = "rpi" if topic.startswith("orderbook.rpi.") else "std" if topic.startswith("orderbook.") else ""
        data = msg.get("data")
        if not kind or not isinstance(data, dict):
            return
        sym = str(data.get("s") or topic.rsplit(".", 1)[-1])
        store = (self.rpi if kind == "rpi" else self.std).setdefault(sym, {"b": {}, "a": {}})
        if msg.get("type") == "snapshot":
            store["b"].clear()
            store["a"].clear()
        try:
            for side in ("b", "a"):
                for e in data.get(side) or []:
                    px = float(e[0])
                    if kind == "std":
                        q = float(e[1])
                    else:  # [цена, обычный объём, RPI-объём]
                        q = float(e[2]) if len(e) > 2 else 0.0
                    if q <= 0:
                        store[side].pop(px, None)
                    else:
                        store[side][px] = q
        except (TypeError, ValueError, IndexError):
            return
        self.count += 1
        if kind == "std":
            now = time.monotonic()
            self.t_last[sym] = now
            if now - self.t_sample.get(sym, 0.0) >= 1.0:
                self.t_sample[sym] = now
                self._sample(sym, now)

    def _sample(self, sym: str, now: float) -> None:
        bk = self.std.get(sym)
        if not bk or not bk["b"] or not bk["a"]:
            return
        mid = (max(bk["b"]) + min(bk["a"])) / 2
        usd = lambda side: sum(p * q for p, q in bk[side].items() if abs(p / mid - 1) <= 0.01)  # noqa: E731
        b, a = usd("b"), usd("a")
        dq = self.hist[sym]
        dq.append((now, (b - a) / (b + a) if b + a > 0 else 0.0))
        while dq and now - dq[0][0] > self.WINDOW:
            dq.popleft()
        for side in ("b", "a"):
            lv = [(p, p * q) for p, q in bk[side].items() if abs(p / mid - 1) <= 0.015]
            vals = sorted(u for _p, u in lv)
            med = vals[len(vals) // 2] if vals else 0.0
            new = {p: u for p, u in lv if u >= max(8 * med, 20_000)}
            prev = self.walls.get((sym, side), {})
            out: dict[float, tuple[float, float]] = {p: (u, prev[p][1] if p in prev else now) for p, u in new.items()}
            for p0, (u0, f0) in prev.items():
                if p0 in out:
                    continue
                cur = bk[side].get(p0, 0.0) * p0
                if now - f0 >= 15 and cur < 0.3 * u0 and abs(p0 / mid - 1) > 0.0008:  # стояла ≥15с и исчезла, цена до неё не дошла — снята, не съедена
                    self.pulls[sym].append((now, side, p0, u0))
            self.walls[(sym, side)] = out
        pq = self.pulls[sym]
        while pq and now - pq[0][0] > self.WINDOW:
            pq.popleft()

    def metrics(self, sym: str) -> Optional[dict]:
        now = time.monotonic()
        if now - self.t_last.get(sym, 0.0) > 10 or not self.hist.get(sym):
            return None
        bk = self.std[sym]
        mid = (max(bk["b"]) + min(bk["a"])) / 2
        hist = self.hist[sym]
        prev = next((v for t, v in reversed(hist) if now - t >= 45), None)
        rp = self.rpi.get(sym)
        rpi_imb: Optional[float] = None
        if rp:
            rb = sum(p * q for p, q in rp["b"].items() if abs(p / mid - 1) <= 0.01)
            ra = sum(p * q for p, q in rp["a"].items() if abs(p / mid - 1) <= 0.01)
            if rb + ra > 0:
                rpi_imb = (rb - ra) / (rb + ra)
        return {"imb": hist[-1][1], "imb_prev": prev, "rpi_imb": rpi_imb, "mid": mid,
                "pulls": [(side, p, u) for t, side, p, u in self.pulls.get(sym, ()) if now - t <= 60]}

    def levels(self, sym: str) -> tuple[list[tuple[float, float]], list[tuple[float, float]]]:
        bk = self.std.get(sym) or {"b": {}, "a": {}}
        return sorted(bk["b"].items(), reverse=True)[:50], sorted(bk["a"].items())[:50]

    async def run(self) -> None:
        delay, fails = 2.0, 0
        urls = ["wss://stream.bybit.com/v5/public/linear", "wss://stream.bytick.com/v5/public/linear"]
        while True:
            try:
                async with websockets.connect(urls[fails % len(urls)], ping_interval=20, ping_timeout=45, max_size=None, open_timeout=30,
                                              family=socket.AF_INET, close_timeout=5) as ws:
                    self.connected, self.subscribed, fails, delay = True, set(), 0, 2.0
                    logger.info("Живой стакан Bybit (orderbook.50 + RPI) подключён")
                    last_sync = 0.0
                    while True:
                        if time.monotonic() - last_sync > 20:
                            last_sync = time.monotonic()
                            want = {x for x in self.symbols_fn() if x}
                            add, drop = sorted(want - self.subscribed), sorted(self.subscribed - want)
                            for i in range(0, len(add), 5):
                                args = [f"orderbook.{k}.{x}" for x in add[i:i + 5] for k in ("50", "rpi")]
                                await ws.send(orjson.dumps({"op": "subscribe", "args": args}).decode())
                            for i in range(0, len(drop), 5):
                                args = [f"orderbook.{k}.{x}" for x in drop[i:i + 5] for k in ("50", "rpi")]
                                await ws.send(orjson.dumps({"op": "unsubscribe", "args": args}).decode())
                            for x in drop:
                                for d_ in (self.std, self.rpi, self.hist, self.pulls, self.t_last, self.t_sample):
                                    d_.pop(x, None)
                                self.walls.pop((x, "b"), None)
                                self.walls.pop((x, "a"), None)
                            self.subscribed = want
                        try:
                            raw = await asyncio.wait_for(ws.recv(), timeout=5)
                        except asyncio.TimeoutError:
                            continue
                        self.on_message(raw)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                fails += 1
                if fails in (1, 5) or fails % 20 == 0:
                    logger.warning(f"Живой стакан Bybit: {e!r} (повтор через {delay:.0f}с) — стакан в подтверждении входа пока нейтральный")
            finally:
                self.connected = False
            await asyncio.sleep(delay)
            delay = min(60.0, delay * 1.7)


def book_edge(buy: bool, m: Optional[dict], liq60: tuple[float, float], liq_thr: float) -> tuple[int, bool, list[str]]:
    """Живой стакан + ликвидации за последнюю минуту -> поправка к оценке входа, запрет, причины.
    Комбинации: каскад ликвидаций против сделки = запрет; вынос в нашу сторону на пустом стакане = бонус."""
    d = 1 if buy else -1
    sc, hard, notes = 0, False, []
    own_liq, against_liq = (liq60[1], liq60[0]) if buy else (liq60[0], liq60[1])  # buy: против нас выбивают лонги
    if against_liq >= 0.5 * liq_thr > 0:
        hard = True
        notes.append(f"каскад ликвидаций ПРОТИВ сделки прямо сейчас ({_fmt_usd(against_liq)} за минуту)")
    if m:
        own = m["imb"] * d
        tr = (m["imb"] - m["imb_prev"]) * d if m.get("imb_prev") is not None else 0.0
        if own >= 0.25 and tr >= 0.1:
            sc += 1
            notes.append(f"спрос в стакане растёт ({m['imb'] * d:+.2f})")
        elif own <= -0.25 and tr <= -0.1:
            sc -= 2
            notes.append(f"стакан и его динамика против сделки ({m['imb'] * d:+.2f})")
        elif own <= -0.5:
            sc -= 1
            notes.append(f"сильный перекос стакана против сделки ({m['imb'] * d:+.2f})")
        r = m.get("rpi_imb")
        if r is not None and r * d >= 0.3:
            sc += 1
            notes.append(f"RPI-ликвидность маркет-мейкеров на нашей стороне ({r * d:+.2f})")
        elif r is not None and r * d <= -0.3:
            sc -= 1
            notes.append(f"RPI-ликвидность против сделки ({r * d:+.2f})")
        want = "a" if buy else "b"  # снята стена на пути цены — путь свободнее; снята поддержка под нами — спуфинг
        pu = m.get("pulls") or []
        if any(sd == want for sd, _p, _u in pu):
            sc += 1
            notes.append("стену на пути цены только что сняли")
        if any(sd != want for sd, _p, _u in pu):
            sc -= 1
            notes.append("поддержку под сделкой только что сняли")
        if own_liq >= 0.5 * liq_thr > 0 and own >= 0.25:
            sc += 1
            notes.append("вынос в нашу сторону + перекос стакана за нас")
    return sc, hard, notes


class BinanceTop:
    """Long/short топ-аккаунтов Binance по позициям (публичный REST, без ключей), кэш 5 минут. Нет данных/монеты на Binance — None."""

    URL = "https://fapi.binance.com/futures/data/topLongShortPositionRatio"

    def __init__(self) -> None:
        self.cache: dict[str, tuple[float, Optional[float]]] = {}
        self._session: Optional[aiohttp.ClientSession] = None

    async def _fetch(self, sym: str) -> Any:
        if self._session is None or self._session.closed:
            self._session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=8), connector=aiohttp.TCPConnector(family=socket.AF_INET))
        async with self._session.get(self.URL, params={"symbol": sym, "period": "1h", "limit": 3}) as r:
            return await r.json(content_type=None)

    KL = "https://fapi.binance.com/fapi/v1/klines"

    async def _fetch_kl(self, sym: str, limit: int) -> Any:
        if self._session is None or self._session.closed:
            self._session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=8), connector=aiohttp.TCPConnector(family=socket.AF_INET))
        async with self._session.get(self.KL, params={"symbol": sym, "interval": "5m", "limit": limit}) as r:
            return await r.json(content_type=None)

    async def klines5(self, sym: str, limit: int = 60) -> list[tuple]:
        """5m-свечи Binance с taker-buy объёмом: (o,h,l,c,v,buy_v,t_sec), от старых к новым; последняя — формирующаяся. Нет монеты/ошибка — []."""
        try:
            rows = await self._fetch_kl(sym, limit)
            if not isinstance(rows, list):
                return []
            return [(float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5]), float(r[9]), int(r[0]) // 1000) for r in rows]
        except Exception as e:  # noqa: BLE001
            logger.debug(f"Binance klines {sym}: {e!r}")
            return []

    async def top_ls(self, sym: str) -> Optional[float]:
        now = time.monotonic()
        hit = self.cache.get(sym)
        if hit and now - hit[0] < 300:
            return hit[1]
        val: Optional[float] = None
        try:
            rows = await self._fetch(sym)
            if isinstance(rows, list) and rows:
                val = float(rows[-1]["longShortRatio"])  # последняя точка; старые записи не используем
                if val <= 0:
                    val = None
        except Exception as e:  # noqa: BLE001
            logger.debug(f"Binance топ-трейдеры {sym}: {e!r}")
        self.cache[sym] = (now, val)
        return val

    async def close(self) -> None:
        if self._session and not self._session.closed:
            await self._session.close()


class CoinalyzeError(Exception):
    pass


def _ca_series(resp: Any) -> dict[str, list[dict]]:
    """[{symbol, history:[...]}] -> {symbol: history}; мусор игнорируется."""
    out: dict[str, list[dict]] = {}
    for it in resp if isinstance(resp, list) else []:
        if isinstance(it, dict) and isinstance(it.get("history"), list):
            out[str(it.get("symbol"))] = [h for h in it["history"] if isinstance(h, dict)]
    return out


def ca_agg_oi(resp: Any) -> list[float]:
    """Суммарный открытый интерес по биржам, почасово, от новых к старым (только моменты, где есть все биржи)."""
    ser = _ca_series(resp)
    if not ser:
        return []
    maps = [{h["t"]: float(h["c"]) for h in hist if "t" in h and "c" in h} for hist in ser.values()]
    common = set.intersection(*[set(m) for m in maps]) if maps else set()
    return [sum(m[t] for m in maps) for t in sorted(common, reverse=True)]


def ca_agg_liq(resp: Any) -> Optional[tuple[float, float]]:
    """Ликвидации за окно запроса по всем биржам: ($ лонгов, $ шортов)."""
    ser = _ca_series(resp)
    if not ser:
        return None
    lo = sum(float(h.get("l") or 0) for hist in ser.values() for h in hist)
    sh = sum(float(h.get("s") or 0) for hist in ser.values() for h in hist)
    return lo, sh


def ca_agg_ls(resp: Any) -> Optional[float]:
    """Соотношение лонгов/шортов (среднее по биржам, последнее значение)."""
    vals = []
    for hist in _ca_series(resp).values():
        for h in reversed(hist):
            with contextlib.suppress(TypeError, ValueError):
                r = float(h["r"])
                if r > 0:
                    vals.append(r)
                    break
    return sum(vals) / len(vals) if vals else None


class CoinalyzeClient:
    """Агрегированные данные деривативов со многих бирж (coinalyze.net, 40 запросов/мин на ключ; каждый символ в запросе = 1 вызов).
    Для монеты берём перпетуалы USDT на Binance, Bybit, OKX и считаем сумму/среднее. Любая ошибка -> данных нет, фильтры нейтральны."""

    BASE = "https://api.coinalyze.net/v1"
    PREFER = ("binance", "bybit", "okx")
    CACHE_TTL = 120.0

    def __init__(self, key: str) -> None:
        self.key = key
        self.by_base: dict[str, list[dict]] = {}
        self.ex_names: dict[str, str] = {}
        self.markets_ts = 0.0
        self.fund_scale = 0.01        # значение funding в API — в процентах (проверяется калибровкой по Bybit); безопасная ошибка = «нейтрально»
        self.last_error = ""
        self.calls = 0
        self._stamps: deque = deque()
        self._cache: dict[str, tuple[float, dict]] = {}
        self._session: Optional[aiohttp.ClientSession] = None
        self._lock = asyncio.Lock()

    async def close(self) -> None:
        if self._session and not self._session.closed:
            await self._session.close()

    async def _fetch(self, path: str, params: dict) -> tuple[int, Any, dict]:
        if self._session is None or self._session.closed:
            self._session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15), connector=aiohttp.TCPConnector(family=socket.AF_INET))
        async with self._session.get(self.BASE + path, params=params, headers={"api_key": self.key}) as r:
            return r.status, await r.json(content_type=None), dict(r.headers)

    async def _acquire(self, n: int) -> None:
        while True:
            now = time.monotonic()
            while self._stamps and now - self._stamps[0] > 60:
                self._stamps.popleft()
            if len(self._stamps) + n <= 36:  # запас от лимита 40/мин
                self._stamps.extend([now] * n)
                return
            await asyncio.sleep(max(0.2, 60 - (now - self._stamps[0]) + 0.1))

    async def get(self, path: str, params: dict, cost: int = 1) -> Any:
        for attempt in range(2):
            await self._acquire(cost)
            self.calls += cost
            try:
                status, body, headers = await self._fetch(path, params)
            except (aiohttp.ClientError, asyncio.TimeoutError, OSError) as e:
                self.last_error = f"сеть: {type(e).__name__}"
                raise CoinalyzeError(self.last_error) from e
            if status == 429 and attempt == 0:
                await asyncio.sleep(min(30.0, float(headers.get("Retry-After") or 5)))
                continue
            if status != 200:
                self.last_error = f"HTTP {status}" + (" (ключ отклонён)" if status in (401, 403) else "")
                raise CoinalyzeError(self.last_error)
            return body
        raise CoinalyzeError("лимит запросов")

    async def load_markets(self) -> None:
        if self.by_base and time.time() - self.markets_ts < 6 * 3600:
            return
        ex = await self.get("/exchanges", {})
        self.ex_names = {str(e.get("code")): str(e.get("name", "")).lower() for e in ex if isinstance(e, dict)}
        rows = await self.get("/future-markets", {})
        by: dict[str, list[dict]] = defaultdict(list)
        for m in rows if isinstance(rows, list) else []:
            if isinstance(m, dict) and m.get("is_perpetual") and str(m.get("quote_asset", "")).upper() == "USDT":
                by[str(m.get("base_asset", "")).upper()].append(m)
        self.by_base, self.markets_ts = dict(by), time.time()

    def pick(self, sym: str) -> list[dict]:
        """Рынки монеты (по одному на биржу из PREFER). sym — тикер вида MEUSDT / 1000PEPEUSDT."""
        base = sym.upper().removesuffix("USDT")
        cands = [base] + [base[len(p):] for p in ("10000", "1000", "1M") if base.startswith(p)]
        for b in cands:
            ms = self.by_base.get(b)
            if ms:
                chosen = []
                for name in self.PREFER:
                    for m in ms:
                        if name in self.ex_names.get(str(m.get("exchange")), "") and m not in chosen:
                            chosen.append(m)
                            break
                return chosen
        return []

    def calibrate(self, raw_bybit: Optional[float], frac_bybit: Optional[float]) -> None:
        """Единицы funding: сравниваем значение Coinalyze по Bybit с фандингом самой Bybit (доля)."""
        if raw_bybit is None or frac_bybit is None or abs(frac_bybit) < 0.00005:
            return
        ratio = raw_bybit / frac_bybit
        if 0.5 < ratio < 2:
            self.fund_scale = 1.0
        elif 50 < ratio < 200:
            self.fund_scale = 0.01

    async def snapshot(self, sym: str, force: bool = False) -> Optional[dict]:
        """{'funding': доля, 'funding_by': {биржа: доля}, 'oi': [новые→старые], 'liq': (long$, short$) за 1ч, 'ls': ratio, 'exchanges': [...]} или None."""
        hit = self._cache.get(sym)
        if hit and not force and time.monotonic() - hit[0] < self.CACHE_TTL:
            return hit[1]
        async with self._lock:
            await self.load_markets()
            ms = self.pick(sym)
            if not ms:
                return None
            syms = ",".join(m["symbol"] for m in ms)
            n, now = len(ms), int(time.time())
            out: dict[str, Any] = {"exchanges": [self.ex_names.get(str(m.get("exchange")), "?") for m in ms]}
            jobs = {
                "fund": ("/funding-rate", {"symbols": syms}),
                "oi": ("/open-interest-history", {"symbols": syms, "interval": "1hour", "from": now - 9 * 3600, "to": now, "convert_to_usd": "true"}),
                "liq": ("/liquidation-history", {"symbols": syms, "interval": "15min", "from": now - 3600, "to": now, "convert_to_usd": "true"}),
                "ls": ("/long-short-ratio-history", {"symbols": syms, "interval": "1hour", "from": now - 4 * 3600, "to": now}),
            }
            res: dict[str, Any] = {}
            for name, (path, params) in jobs.items():
                try:
                    res[name] = await self.get(path, params, cost=n)
                except CoinalyzeError as e:
                    logger.warning(f"Coinalyze {path}: {e}")
            raw = {}
            for it in res.get("fund") or []:
                with contextlib.suppress(KeyError, TypeError, ValueError):
                    raw[self.ex_names.get(str(next(m["exchange"] for m in ms if m["symbol"] == it["symbol"])), "?")] = float(it["value"])
            out["funding_raw"] = raw
            out["funding_by"] = {k: v * self.fund_scale for k, v in raw.items()}
            out["funding"] = (sum(out["funding_by"].values()) / len(out["funding_by"])) if out["funding_by"] else None
            out["oi"] = ca_agg_oi(res.get("oi"))
            out["liq"] = ca_agg_liq(res.get("liq"))
            out["ls"] = ca_agg_ls(res.get("ls"))
            if not any(out.get(k) for k in ("funding", "oi", "liq", "ls")):
                return None
            self._cache[sym] = (time.monotonic(), out)
            return out


async def _ca_delta5(ca: "CoinalyzeClient", sym: str) -> dict[int, tuple[float, float]]:
    """Объём и taker-buy объём 5m-свечей, СУММАРНО по биржам Coinalyze: {t_sec: (v, buy_v)}. Кэш 60 с. Нет данных — {}."""
    hit = ca._cache.get("d5:" + sym)
    if hit and time.monotonic() - hit[0] < 60:
        return hit[1]
    out: dict[int, tuple[float, float]] = {}
    async with ca._lock:
        await ca.load_markets()
        ms = ca.pick(sym)
        if not ms:
            return {}
        now = int(time.time())
        try:
            data = await ca.get("/ohlcv-history", {"symbols": ",".join(m["symbol"] for m in ms), "interval": "5min", "from": now - 5 * 3600, "to": now}, cost=len(ms))
        except CoinalyzeError as e:
            logger.debug(f"Coinalyze ohlcv {sym}: {e}")
            return {}
    for it in data or []:
        for h in (it.get("history") or []) if isinstance(it, dict) else []:
            try:
                t = int(h["t"])
                v, bv = out.get(t, (0.0, 0.0))
                out[t] = (v + float(h["v"]), bv + float(h["bv"]))
            except (KeyError, TypeError, ValueError):
                continue
    ca._cache["d5:" + sym] = (time.monotonic(), out)
    return out


class BybitTrader:
    """Автоторговля: по подтверждённому сигналу открывает рыночную позицию на фиксированный объём с биржевыми SL/TP
    (они стоят на стороне Bybit и работают, даже если бот выключен), затем следит за позицией: переносит стоп в
    безубыток и сообщает о закрытии с PnL."""

    def __init__(self, s: Settings, storage: Storage, notifier: Any) -> None:
        self.s = s
        self.storage = storage
        self.notifier = notifier
        self.cfg = TradeConfig()
        self.keys: dict[str, dict[str, str]] = {}
        self.trades: dict[str, dict] = {}
        self.daily: dict[str, Any] = {"day": "", "pnl": 0.0, "n": 0, "wins": 0}
        self.inst: dict[str, dict] = {}
        self.offset_ms = 0
        self.last_skip = ""
        self.waiting: dict[str, dict] = {}  # сигналы, ждущие подтверждения входа
        self._retry = False
        self.last_error = ""
        self._lock = asyncio.Lock()
        self._session: Optional[aiohttp.ClientSession] = None
        self._tasks: set[asyncio.Task] = set()
        self._loss_notified = ""
        self.streak = 0
        self.funnel: dict[str, int] = defaultdict(int)  # счётчики: сколько сигналов пришло и где отсеялось
        self.liq = LiquidationFeed(lambda: set())
        self.book = BookFeed(lambda: set())
        self.bn = BinanceTop()
        self.liq_thr_last: dict[str, float] = {}
        self.ca: Optional[CoinalyzeClient] = CoinalyzeClient(s.coinalyze_key) if getattr(s, "coinalyze_key", "") else None

    # --- состояние ---
    async def load(self) -> None:
        try:
            raw = await self.storage.kv_get("trade_cfg")
            if raw:
                data = orjson.loads(raw)
                for f in dataclasses.fields(TradeConfig):
                    if f.name in data:
                        with contextlib.suppress(TypeError, ValueError):
                            setattr(self.cfg, f.name, type(getattr(self.cfg, f.name))(data[f.name]))
            raw = await self.storage.kv_get("bybit_keys")
            if raw:
                self.keys = {k: {"key": str(v.get("key", "")), "secret": str(v.get("secret", ""))} for k, v in orjson.loads(raw).items()}
            raw = await self.storage.kv_get("trade_state")
            if raw:
                st = orjson.loads(raw)
                self.trades = dict(st.get("trades") or {})
                self.daily = dict(st.get("daily") or self.daily)
                self.streak = int(st.get("streak") or 0)
        except Exception:
            logger.exception("Не удалось загрузить настройки автоторговли")
        if self.cfg.env not in BYBIT_BASES:
            self.cfg.env = "testnet"
        if self.cfg.levels == "signal":
            self.cfg.levels = "analysis"
        if self.cfg.enabled:
            logger.warning(f"Автоторговля ВКЛЮЧЕНА ({self.cfg.env}), открытых позиций из прошлого запуска: {len(self.trades)}")

    async def save_cfg(self) -> None:
        with contextlib.suppress(Exception):
            await self.storage.kv_set("trade_cfg", orjson.dumps(dataclasses.asdict(self.cfg)).decode())

    async def save_keys(self) -> None:
        with contextlib.suppress(Exception):
            await self.storage.kv_set("bybit_keys", orjson.dumps(self.keys).decode())

    async def save_state(self) -> None:
        with contextlib.suppress(Exception):
            await self.storage.kv_set("trade_state", orjson.dumps({"trades": self.trades, "daily": self.daily, "streak": self.streak}).decode())

    async def close(self) -> None:
        if self._session and not self._session.closed:
            await self._session.close()
        if self.ca:
            await self.ca.close()

    def _today(self) -> str:
        return datetime.now().strftime("%Y-%m-%d")

    def _daily(self) -> dict:
        if self.daily.get("day") != self._today():
            self.daily = {"day": self._today(), "pnl": 0.0, "n": 0, "wins": 0}
        return self.daily

    # --- настройки ---
    def has_keys(self, env: Optional[str] = None) -> bool:
        k = self.keys.get(env or self.cfg.env) or {}
        return bool(k.get("key") and k.get("secret"))

    def masked(self, env: Optional[str] = None) -> str:
        k = (self.keys.get(env or self.cfg.env) or {}).get("key", "")
        return f"…{k[-4:]}" if k else ""

    def apply_profile(self, name: str) -> str:
        label, conf, rr, vconf, ev, eblock, wblock = TRADE_PROFILES[name]
        self.cfg.profile, self.cfg.min_conf, self.cfg.min_rr = name, conf, rr
        self.cfg.edge_block, self.cfg.wall_block = eblock, wblock
        self.s.min_confidence, self.s.min_evidence_types = vconf, ev
        return f"Профиль: {label}"

    def set_keys(self, env: str, key: str, secret: str) -> None:
        self.keys[env] = {"key": key.strip(), "secret": secret.strip()}

    def set_param(self, name: str, raw: str) -> str:
        """Меняет настройку с проверкой диапазона. ValueError с понятным текстом при ошибке."""
        raw = str(raw).strip().replace(",", ".")
        if name in TRADE_PARAMS:
            field, typ, lo, hi, title = TRADE_PARAMS[name]
            try:
                val = typ(float(raw)) if typ is int else float(raw)
            except ValueError:
                raise ValueError(f"{title}: нужно число") from None
            if not (lo <= val <= hi) or not math.isfinite(val):
                raise ValueError(f"{title}: допустимо {lo:g}–{hi:g}")
            setattr(self.cfg, field, val)
            return f"{title}: {val:g}"
        if name in TRADE_ENUMS:
            field, allowed = TRADE_ENUMS[name]
            if raw not in allowed:
                raise ValueError(f"Допустимо: {', '.join(allowed)}")
            setattr(self.cfg, field, raw)
            return f"{name}: {raw}"
        if name == "be":
            self.cfg.be = raw.lower() in ("1", "on", "true", "да", "вкл")
            return "Безубыток: " + ("вкл" if self.cfg.be else "выкл")
        raise ValueError("Неизвестная настройка")

    # --- REST ---
    async def _send(self, method: str, url: str, headers: dict, body: Optional[str]) -> dict:
        if self._session is None or self._session.closed:
            self._session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=12), connector=aiohttp.TCPConnector(family=socket.AF_INET))
        async with self._session.request(method, url, headers=headers, data=body) as r:
            if r.status in (401, 403, 429) and "json" not in (r.headers.get("Content-Type") or ""):
                hint = {401: "ключ отклонён", 403: "доступ запрещён (IP/регион? попробуйте VPN или белый список IP)", 429: "лимит запросов"}[r.status]
                raise TradeError(f"HTTP {r.status}: {hint}", r.status)
            return await r.json(content_type=None)

    async def _request(self, method: str, path: str, params: Optional[dict] = None, signed: bool = True) -> dict:
        creds = self.keys.get(self.cfg.env) or {}
        if signed and not (creds.get("key") and creds.get("secret")):
            raise TradeError("API-ключи не заданы")
        params = params or {}
        last: Optional[BaseException] = None
        for base in BYBIT_BASES[self.cfg.env]:
            for attempt in range(2):
                ts = str(int(time.time() * 1000) + self.offset_ms)
                recv = "10000"
                if method == "GET":
                    payload = "&".join(f"{k}={v}" for k, v in params.items())
                    url, body = base + path + (f"?{payload}" if payload else ""), None
                else:
                    payload = orjson.dumps(params).decode()
                    url, body = base + path, payload
                headers = {"Content-Type": "application/json"}
                if signed:
                    headers.update({
                        "X-BAPI-API-KEY": creds["key"], "X-BAPI-TIMESTAMP": ts, "X-BAPI-RECV-WINDOW": recv,
                        "X-BAPI-SIGN": bybit_sign(creds["secret"], ts, creds["key"], recv, payload),
                    })
                try:
                    data = await self._send(method, url, headers, body)
                except TradeError:
                    raise
                except (aiohttp.ClientError, asyncio.TimeoutError, OSError) as e:
                    last = e
                    break  # следующее зеркало
                if data.get("retCode") == 10002 and attempt == 0:
                    await self.sync_time(base)
                    continue
                return data
        raise TradeError(f"нет связи с Bybit ({type(last).__name__ if last else 'ошибка'})")

    async def _call(self, method: str, path: str, params: Optional[dict] = None, signed: bool = True, ok_codes: tuple = ()) -> dict:
        data = await self._request(method, path, params, signed)
        rc = data.get("retCode")
        if rc not in (0, None) and rc not in ok_codes:
            hint = BYBIT_HINTS.get(rc, "")
            raise TradeError(f"{data.get('retMsg', 'ошибка')} (код {rc})" + (f". {hint}" if hint else ""), int(rc))
        return data

    async def sync_time(self, base: Optional[str] = None) -> None:
        try:
            data = await self._call("GET", "/v5/market/time", signed=False)
            srv = int(data.get("time") or int(float((data.get("result") or {}).get("timeSecond", 0)) * 1000))
            if srv:
                self.offset_ms = srv - int(time.time() * 1000)
        except Exception as e:
            logger.warning(f"Синхронизация времени с Bybit не удалась: {e!r}")

    async def _public(self, path: str, params: dict) -> dict:
        """Публичные данные РЕАЛЬНОГО рынка (свечи для анализа берём всегда с live, даже если торгуем на testnet)."""
        query = "&".join(f"{k}={v}" for k, v in params.items())
        last: Optional[BaseException] = None
        for base in BYBIT_BASES["live"]:
            try:
                data = await self._send("GET", f"{base}{path}?{query}", {"Content-Type": "application/json"}, None)
                if data.get("retCode") in (0, None):
                    return data
                last = TradeError(str(data.get("retMsg")), data.get("retCode"))
            except TradeError:
                raise
            except (aiohttp.ClientError, asyncio.TimeoutError, OSError) as e:
                last = e
        raise TradeError(f"нет рыночных данных для анализа ({type(last).__name__ if last else 'ошибка'})")

    async def klines(self, sym: str, interval: str, limit: int) -> Bars:
        data = await self._public("/v5/market/kline", {"category": "linear", "symbol": sym, "interval": interval, "limit": limit})
        rows = (data.get("result") or {}).get("list") or []
        return [(float(r[2]), float(r[3]), float(r[4])) for r in reversed(rows)]  # Bybit отдаёт от новых к старым

    async def analyze(self, sym: str, buy: bool) -> Plan:
        k15, k1h, k4h = await asyncio.gather(self.klines(sym, "15", 120), self.klines(sym, "60", 200), self.klines(sym, "240", 120))
        tk = await self._public("/v5/market/tickers", {"category": "linear", "symbol": sym})
        rows = (tk.get("result") or {}).get("list") or []
        p0 = float(rows[0].get("lastPrice") or 0) if rows else 0.0
        to24 = 0.0
        with contextlib.suppress(Exception):
            to24 = float(rows[0].get("turnover24h") or 0) if rows else 0.0
        if self.cfg.min_turnover_m > 0 and 0 < to24 < self.cfg.min_turnover_m * 1e6:
            return Plan(False, f"малый оборот монеты ({_fmt_usd(to24)} за 24 ч < {self.cfg.min_turnover_m:g}M) — риск проскальзывания и манипуляций")
        plan = plan_trade(buy, p0, k15, k1h, k4h, self.cfg)
        if not plan.ok or not self.cfg.edge_filter:
            return plan
        funding: Optional[float] = None
        oi: list[float] = []
        btc: list[float] = []
        with contextlib.suppress(Exception):
            funding = float(rows[0].get("fundingRate")) if rows and rows[0].get("fundingRate") not in (None, "") else None
        with contextlib.suppress(Exception):
            d = await self._public("/v5/market/open-interest", {"category": "linear", "symbol": sym, "intervalTime": "1h", "limit": 8})
            oi = [float(r["openInterest"]) for r in (d.get("result") or {}).get("list") or []]
        if sym != "BTCUSDT":
            with contextlib.suppress(Exception):
                btc = [b[2] for b in await self.klines("BTCUSDT", "60", 8)]
        d = 1 if buy else -1
        tp_px = p0 * (1 + d * plan.tp_f)
        imb, wall = None, None
        with contextlib.suppress(Exception):
            bids, asks = self.book.levels(sym) if (self.cfg.book_ws and self.book.metrics(sym)) else ([], [])
            if not bids or not asks:
                bk = await self._public("/v5/market/orderbook", {"category": "linear", "symbol": sym, "limit": 50})
                res = bk.get("result") or {}
                bids = [(float(x[0]), float(x[1])) for x in res.get("b") or []]
                asks = [(float(x[0]), float(x[1])) for x in res.get("a") or []]
            imb, wall = book_analysis(buy, p0, bids, asks, tp_px)
        turnover = 0.0
        with contextlib.suppress(Exception):
            turnover = float(rows[0].get("turnover24h") or 0)
        liq_thr = max(50_000.0, turnover / 144 * 0.15) if (turnover or self.liq.count) else 0.0
        liq = self.liq.summary(sym) if self.liq.count else None
        self.liq_thr_last[sym] = liq_thr
        ls: Optional[float] = None
        if self.cfg.coinalyze and self.ca:  # агрегированные данные по биржам точнее данных одной Bybit — подменяем ими
            snap = None
            with contextlib.suppress(Exception):
                snap = await self.ca.snapshot(sym)
            if snap:
                self.ca.calibrate((snap.get("funding_raw") or {}).get("bybit"), funding)
                snap["funding"] = (sum(v * self.ca.fund_scale for v in snap["funding_raw"].values()) / len(snap["funding_raw"])) if snap.get("funding_raw") else None
                funding = snap["funding"] if snap["funding"] is not None else funding
                oi = snap["oi"] if len(snap.get("oi") or []) >= 7 else oi
                if snap.get("liq") is not None:
                    liq, liq_thr = snap["liq"], max(150_000.0, turnover / 24 * 0.5)
                ls = snap.get("ls")
        top = await self.bn.top_ls(sym) if self.cfg.binance_data else None
        sc, notes = edge_score(buy, funding, oi, [b[2] for b in k1h], btc, sym == "BTCUSDT", imb, liq, liq_thr, ls, top)
        plan.edge, plan.edge_note = sc, "; ".join(notes)
        if sc <= -self.cfg.edge_block:
            return Plan(False, "позиционирование против сделки: " + (plan.edge_note or f"оценка ≤ −{self.cfg.edge_block}"), trend=plan.trend, edge=sc, edge_note=plan.edge_note)
        if wall and self.cfg.wall_block:  # плотная стена в стакане на пути: цель — перед ней, если потенциала всё ещё хватает
            new_tp = wall[0] * (1 - d * 0.0007)
            new_f = abs(new_tp - p0) / p0
            if plan.sl_f > 0 and new_f / plan.sl_f >= c_rr(self.cfg):
                plan.tp_f, plan.rr = new_f, new_f / plan.sl_f
                plan.tp_note += f" → укорочен перед стеной в стакане {_fmt_price(wall[0])} ({_fmt_usd(wall[1])})"
            elif self.cfg.rr_fallback and new_f > 0 and min(plan.sl_f, new_f / self.cfg.fallback_rr) >= 0.6 * plan.atr_f:
                plan.sl_f = min(plan.sl_f, new_f / self.cfg.fallback_rr)
                plan.tp_f, plan.rr, plan.fallback, plan.sl_note = new_f, new_f / plan.sl_f, True, "сжат под R:R"
                plan.tp_note += f" → перед стеной в стакане {_fmt_price(wall[0])} ({_fmt_usd(wall[1])}), потенциал ограничен"
            else:
                return Plan(False, f"плотная стена в стакане {_fmt_price(wall[0])} ({_fmt_usd(wall[1])}) закрывает путь к цели", trend=plan.trend, edge=sc, edge_note=plan.edge_note)
        return plan

    async def instrument(self, sym: str) -> dict:
        info = self.inst.get(sym)
        if info:
            return info
        data = await self._call("GET", "/v5/market/instruments-info", {"category": "linear", "symbol": sym}, signed=False)
        rows = (data.get("result") or {}).get("list") or []
        if not rows:
            raise TradeError(f"{sym} нет среди USDT-перпетуалов Bybit")
        r = rows[0]
        lot, pf, lf = r.get("lotSizeFilter") or {}, r.get("priceFilter") or {}, r.get("leverageFilter") or {}
        info = {"tick": float(pf.get("tickSize") or 0), "step": float(lot.get("qtyStep") or 0), "minqty": float(lot.get("minOrderQty") or 0),
                "minnot": float(lot.get("minNotionalValue") or 5), "maxlev": float(lf.get("maxLeverage") or 1), "ok": r.get("status") == "Trading"}
        if info["tick"] <= 0 or info["step"] <= 0:
            raise TradeError(f"{sym}: не удалось получить шаги цены/объёма")
        self.inst[sym] = info
        return info

    async def last_price(self, sym: str) -> float:
        data = await self._call("GET", "/v5/market/tickers", {"category": "linear", "symbol": sym}, signed=False)
        rows = (data.get("result") or {}).get("list") or []
        p = float(rows[0].get("lastPrice") or 0) if rows else 0.0
        if p <= 0:
            raise TradeError(f"{sym}: нет цены")
        return p

    async def positions(self) -> dict[str, dict]:
        data = await self._call("GET", "/v5/position/list", {"category": "linear", "settleCoin": "USDT", "limit": "200"})
        out: dict[str, dict] = {}
        for r in (data.get("result") or {}).get("list") or []:
            try:
                if float(r.get("size") or 0) > 0:
                    out[r["symbol"]] = r
            except (ValueError, KeyError, TypeError):
                continue
        return out

    async def check_keys(self) -> str:
        """Проверка ключей: связь, права, баланс. Предупреждает, если у ключа есть право вывода средств."""
        env = self.cfg.env
        if not self.has_keys():
            return f"❌ Ключи для {env} не заданы."
        lines = [f"🔌 <b>Проверка Bybit ({env})</b>"]
        try:
            await self.sync_time()
            data = await self._call("GET", "/v5/user/query-api")
            res = data.get("result") or {}
            perms = res.get("permissions") or {}
            flat = [p for v in perms.values() if isinstance(v, list) for p in v]
            if str(res.get("readOnly")) == "1":
                lines.append("❌ Ключ только для чтения — нужны права на торговлю.")
            else:
                lines.append("✅ Ключ принят, торговля разрешена" if (perms.get("ContractTrade") or perms.get("Derivatives")) else "⚠️ Не вижу права Contract/Derivatives Trade — включите в настройках ключа.")
            if "Withdraw" in flat:
                lines.append("🚨 У ключа включён ВЫВОД СРЕДСТВ! Создайте новый ключ без этого права.")
        except TradeError as e:
            lines.append(f"❌ {html.escape(str(e))}")
            return "\n".join(lines)
        bal = None
        for acc in ("UNIFIED", "CONTRACT"):
            try:
                data = await self._call("GET", "/v5/account/wallet-balance", {"accountType": acc, "coin": "USDT"})
                lst = (data.get("result") or {}).get("list") or []
                if lst:
                    coins = lst[0].get("coin") or []
                    c0 = coins[0] if coins else {}
                    bal = float(c0.get("walletBalance") or lst[0].get("totalWalletBalance") or 0)
                    lines.append(f"💰 Баланс USDT: {bal:,.2f} ({acc})".replace(",", " "))
                    break
            except TradeError:
                continue
        if bal is None:
            lines.append("⚠️ Баланс получить не удалось (проверьте права «Wallet/Account»).")
        elif bal < self.cfg.size_usdt / max(1, self.cfg.leverage):
            lines.append("⚠️ Баланса не хватит на маржу выбранного объёма.")
        return "\n".join(lines)

    # --- вход по сигналу ---
    def submit(self, v: Any) -> None:
        self.funnel["сигналов от бота"] += 1
        if not self.cfg.enabled:
            self.funnel["пришло при ВЫКЛЮЧЕННОЙ торговле"] += 1
            return
        t = asyncio.get_running_loop().create_task(self.on_signal(v))
        self._tasks.add(t)
        t.add_done_callback(self._tasks.discard)

    async def _say(self, text: str) -> None:
        if not self._retry:
            await self.notifier.send(text)

    async def ohlcv(self, sym: str, interval: str, limit: int) -> list[tuple[float, float, float, float, float]]:
        data = await self._public("/v5/market/kline", {"category": "linear", "symbol": sym, "interval": interval, "limit": limit})
        rows = (data.get("result") or {}).get("list") or []
        return [(float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5])) for r in reversed(rows)]

    async def candles5(self, sym: str) -> list[tuple]:
        """5m-свечи для оценки входа: Binance (taker-buy -> реальная дельта), объём/дельта по биржам из Coinalyze, если покрыто; иначе Bybit без дельты."""
        rows: list[tuple] = []
        if self.cfg.binance_data:
            rows = await self.bn.klines5(sym, 60)
        if len(rows) < 30:
            return await self.ohlcv(sym, "5", 60)
        if self.cfg.coinalyze and self.ca:
            agg: dict[int, tuple[float, float]] = {}
            with contextlib.suppress(Exception):
                agg = await _ca_delta5(self.ca, sym)
            if agg and sum(1 for r in rows if r[6] in agg) >= 0.9 * len(rows):  # объём всех бирж: единый масштаб для всех свечей
                rows = [(r[0], r[1], r[2], r[3], agg[r[6]][0], agg[r[6]][1], r[6]) if r[6] in agg else r for r in rows]
        return rows

    async def _poll_waiting(self) -> None:
        now = time.time()
        for key, w in list(self.waiting.items()):
            if now >= w["until"]:
                self.waiting.pop(key, None)
                self.funnel["подтверждение не пришло"] += 1
                await self.notifier.send(f"⌛ <b>{html.escape(key)}</b>: подтверждения входа не было {self.cfg.retest_minutes} мин — сделку не открываю.")
                continue
            if now < w["next"]:
                continue
            w["next"] = now + 20
            async with self._lock:
                self._retry = True
                try:
                    await self._open(w["v"])
                except Exception as e:  # noqa: BLE001
                    logger.warning(f"Повторная проверка входа {key}: {e}")
                finally:
                    self._retry = False

    def _skip(self, why: str) -> None:
        for key, label in (("направление", "направление"), ("уверенность", "уверенность"), ("вдогонку", "вдогонку"), ("лимит убытка", "дневной лимит"), ("уже в позиции", "уже в позиции"),
                           ("лимит позиций", "лимит позиций"), ("недоступны", "монета недоступна"), ("есть позиция", "чужая позиция"), ("цена ушла", "проскальзывание"),
                           ("объём ниже", "мин. объём"), ("тренд", "против тренда"), ("позиционирование", "позиционирование"), ("стен", "стена в стакане"),
                           ("оборот", "малый оборот"), ("потенциал", "мало потенциала"), ("сопротивлен", "мало потенциала"), ("стоп слишком", "стоп слишком далеко")):
            if key in why:
                self.funnel["пропуск: " + label] += 1
                break
        else:
            self.funnel["пропуск: прочее"] += 1
        self.last_skip = f"{datetime.now().strftime('%H:%M')} {why}"
        logger.info(f"Автоторговля: пропуск — {why}")

    async def on_signal(self, v: Any) -> None:
        if not self.cfg.enabled:
            return
        async with self._lock:
            try:
                await self._open(v)
            except TradeError as e:
                self.last_error = str(e)
                logger.warning(f"Автоторговля: ошибка входа {v.symbol}: {e}")
                await self.notifier.send(f"⚠️ <b>Не удалось войти {html.escape(v.symbol)}</b>\n{html.escape(str(e))}")
            except Exception:
                logger.exception("Автоторговля: непредвиденная ошибка входа")
                await self.notifier.send(f"⚠️ Автоторговля: внутренняя ошибка при входе {html.escape(v.symbol)} (см. лог)")

    async def _open(self, v: Any) -> None:
        c = self.cfg
        buy = v.direction == "bull"
        if c.direction == "long" and not buy or c.direction == "short" and buy:
            return self._skip(f"{v.symbol}: направление отключено в настройках")
        use_conf = bool(getattr(self.s, "use_confidence", True))
        floor = c.min_conf - (10 if c.levels == "analysis" and c.edge_filter else 0)  # при подтверждении позиционированием порог ниже на 10
        if use_conf and v.confidence < floor:
            return self._skip(f"{v.symbol}: уверенность {v.confidence:.0f}% < {floor}%")
        d = self._daily()
        if c.max_daily_loss > 0 and d["pnl"] <= -c.max_daily_loss:
            self._skip(f"{v.symbol}: достигнут дневной лимит убытка")
            if self._loss_notified != d["day"]:
                self._loss_notified = d["day"]
                await self.notifier.send(f"🧯 Дневной лимит убытка достигнут ({d['pnl']:+.2f} USDT) — новые входы на сегодня отключены.")
            return
        if v.symbol in self.trades:
            return self._skip(f"{v.symbol}: уже в позиции")
        limit = 1 if c.single else c.max_positions
        if len(self.trades) >= limit:
            return self._skip(f"{v.symbol}: лимит позиций ({limit})")
        sym = exchange_symbol("bybit", v.symbol)
        info = await self.instrument(sym)
        if not info["ok"]:
            return self._skip(f"{v.symbol}: торги по монете на Bybit сейчас недоступны")
        if sym in await self.positions():
            return self._skip(f"{v.symbol}: на бирже уже есть позиция по монете (не трогаю)")
        last = await self.last_price(sym)
        if v.price > 0 and abs(last / v.price - 1) > 0.02:
            return self._skip(f"{v.symbol}: цена ушла >1% от сигнала ({v.price:g} → {last:g})")
        qty = quant(c.size_usdt / last, info["step"], ROUND_DOWN)
        if float(qty) < info["minqty"] or float(qty) * last < info["minnot"]:
            need = max(info["minqty"] * last, info["minnot"])
            await self.notifier.send(f"⚠️ {html.escape(v.symbol)}: объём {c.size_usdt:g} USDT меньше минимума биржи (≈{need:.1f} USDT). Увеличьте объём в меню.")
            return self._skip(f"{v.symbol}: объём ниже минимума биржи")
        lev = max(1, int(info["maxlev"]) if c.lev_max else min(c.leverage, int(info["maxlev"])))
        await self._call("POST", "/v5/position/set-leverage", {"category": "linear", "symbol": sym, "buyLeverage": str(lev), "sellLeverage": str(lev)}, ok_codes=(110043,))
        plan: Optional[Plan] = None
        if c.levels == "analysis":
            plan = await self.analyze(sym, buy)  # ошибка данных -> TradeError -> сделки нет (безопасно)
            if not plan.ok:
                self._skip(f"{v.symbol}: {plan.why}")
                return await self._say(f"⏭ <b>{html.escape(v.symbol)} {'LONG' if buy else 'SHORT'} пропущен</b>: {html.escape(plan.why)}")
            if use_conf and v.confidence < c.min_conf and plan.edge < 2:
                self._skip(f"{v.symbol}: уверенность {v.confidence:.0f}% < {c.min_conf}% и нет подтверждения позиционированием")
                return await self._say(f"⏭ <b>{html.escape(v.symbol)} {'LONG' if buy else 'SHORT'} пропущен</b>: уверенность {v.confidence:.0f}% ниже {c.min_conf}%, а позиционирование не подтверждает ({plan.edge:+.0f})")
            if v.price > 0 and plan.atr_f > 0 and abs(last / v.price - 1) > 0.6 * plan.atr_f:
                self._skip(f"{v.symbol}: цена уже ушла от сигнала на {abs(last / v.price - 1) * 100:.2f}% (вдогонку не входим)")
                return await self._say(f"⏭ <b>{html.escape(v.symbol)} {'LONG' if buy else 'SHORT'} пропущен</b>: цена уже ушла от сигнала на {abs(last / v.price - 1) * 100:.2f}% — вдогонку не входим")
            d = 1 if buy else -1
            sl, tp, mode = quant(last * (1 - d * plan.sl_f), info["tick"], ROUND_HALF_UP), quant(last * (1 + d * plan.tp_f), info["tick"], ROUND_HALF_UP), "analysis"
        else:
            sl, tp, mode = calc_levels(buy, last, c, v, info["tick"])
        if sl <= 0 or tp <= 0:
            raise TradeError("не удалось рассчитать стоп/тейк")
        qnote = ""
        if c.entry_mode == "confirm":
            q, hard, qn = entry_quality(buy, await self.candles5(sym))
            if c.book_ws:
                bq, bhard, bn = book_edge(buy, self.book.metrics(sym), self.liq.summary(sym, 60.0), self.liq_thr_last.get(sym, 50_000.0))
                q, hard, qn = max(0, min(10, q + bq)), hard or bhard, qn + bn
            if hard or q < c.entry_q:
                w = self.waiting.get(v.symbol)
                first = w is None
                if first:
                    self.waiting[v.symbol] = {"v": v, "until": time.time() + c.retest_minutes * 60, "next": time.time() + 20}
                else:
                    w["v"] = v if not self._retry else w["v"]
                self.funnel["ждём подтверждения"] += first
                self._skip(f"{v.symbol}: вход пока слабый (оценка {q}/{c.entry_q}) — жду подтверждения")
                if first:
                    until = datetime.now() + timedelta(minutes=c.retest_minutes)
                    await self.notifier.send(f"🔎 <b>{html.escape(v.symbol)} {'LONG' if buy else 'SHORT'}</b>: сигнал есть, но момент входа слабый ({q}/10, нужно ≥ {c.entry_q}).\n"
                                             + ("• " + "\n• ".join(qn) + "\n" if qn else "") + f"Слежу за 5m-свечами до {until.strftime('%H:%M')}, войду только после подтверждения.")
                return
            qnote = f"{q}/10" + (": " + "; ".join(qn) if qn else "")
            self.waiting.pop(v.symbol, None)
        link = f"of{int(time.time())}{random.randint(1000, 9999)}"
        order_type, limit_px, entry_ref = "Market", None, last
        if c.entry_mode == "retest" and plan is not None and plan.atr_f > 0:
            d = 1 if buy else -1
            sl_f_now = abs(last - float(sl)) / last
            off = min(max(0.25 + 0.2 * max(0.0, plan.ext - 1.0), 0.25) * plan.atr_f, 0.5 * sl_f_now, 0.012)  # глубже, если цена уже растянута
            lp = quant(last * (1 - d * off), info["tick"], ROUND_HALF_UP)
            if abs(float(lp) - last) >= 2 * info["tick"] and ((float(sl) < float(lp) < last) if buy else (last < float(lp) < float(sl))) and ((float(lp) < float(tp)) if buy else (float(lp) > float(tp))):
                order_type, limit_px, entry_ref = "Limit", lp, float(lp)
                qty = quant(c.size_usdt / entry_ref, info["step"], ROUND_DOWN)
                if float(qty) < info["minqty"] or float(qty) * entry_ref < info["minnot"]:
                    order_type, limit_px, entry_ref = "Market", None, last
                    qty = quant(c.size_usdt / last, info["step"], ROUND_DOWN)
        body = {
            "category": "linear", "symbol": sym, "side": "Buy" if buy else "Sell", "orderType": order_type, "qty": dnum(qty),
            "takeProfit": dnum(tp), "stopLoss": dnum(sl), "tpTriggerBy": "LastPrice", "slTriggerBy": "LastPrice",
            "tpslMode": "Full", "positionIdx": 0, "orderLinkId": link,
        }
        if limit_px is not None:
            body.update({"price": dnum(limit_px), "timeInForce": "GTC"})
        try:
            await self._call("POST", "/v5/order/create", body)
        except TradeError as e:
            if e.code is not None:
                raise
            await asyncio.sleep(2)  # результат неизвестен (обрыв сети) — сверяемся с биржей
            if sym not in await self.positions():
                raise
        entry = entry_ref
        if limit_px is None:
            with contextlib.suppress(Exception):
                await asyncio.sleep(0.8)
                p = (await self.positions()).get(sym)
                if p and float(p.get("avgPrice") or 0) > 0:
                    entry = float(p["avgPrice"])
        if limit_px is not None:
            self.trades[v.symbol] = {
                "sym": sym, "buy": buy, "qty": float(qty), "entry": entry, "sl": float(sl), "tp": float(tp), "ts": time.time(),
                "be_done": False, "lev": lev, "size": c.size_usdt, "gone": 0.0, "mode": mode, "pending": link, "until": time.time() + c.retest_minutes * 60,
            }
            await self.save_state()
            self.funnel["лимитных заявок"] += 1
            rr_new = abs(float(tp) - entry) / max(1e-12, abs(entry - float(sl)))
            until = datetime.now() + timedelta(minutes=c.retest_minutes)
            return await self.notifier.send(
                f"⏳ <b>Лимитный вход {'LONG 🟢' if buy else 'SHORT 🔴'} {html.escape(v.symbol)}</b> · {c.env.upper()}\n"
                f"Ждём откат до {_fmt_price(entry)} (сейчас {_fmt_price(last)}, {abs(entry / last - 1) * 100:.2f}% лучше) · до {until.strftime('%H:%M')}\n"
                f"Стоп {_fmt_price(float(sl))} · Тейк {_fmt_price(float(tp))} · R:R с лимитки {rr_new:.1f}"
                + (f"\n📐 Потенциал: стоп {plan.sl_note}, тейк {plan.tp_note}" if plan else "")
                + (f"\n🧠 Позиционирование ({plan.edge:+.0f}): {plan.edge_note}" if plan and plan.edge_note else "")
                + "\nНе откатит — заявка отменится, сделки не будет."
            )
        self.trades[v.symbol] = {
            "sym": sym, "buy": buy, "qty": float(qty), "entry": entry, "sl": float(sl), "tp": float(tp), "ts": time.time(),
            "be_done": False, "lev": lev, "size": c.size_usdt, "gone": 0.0, "mode": mode,
        }
        await self.save_state()
        self.funnel["вошли"] += 1
        word = "LONG 🟢" if buy else "SHORT 🔴"
        pct = lambda x: f"{(x / entry - 1) * 100:+.2f}%"  # noqa: E731
        await self.notifier.send(
            f"🤖 <b>Вход {word} {html.escape(v.symbol)}</b> · {c.env.upper()}\n"
            f"Объём {c.size_usdt:g} USDT ×{lev} · вход ≈ {_fmt_price(entry)}\n"
            f"Стоп {_fmt_price(float(sl))} ({pct(float(sl))}) · Тейк {_fmt_price(float(tp))} ({pct(float(tp))})"
            + (f"\n📐 Потенциал: стоп {plan.sl_note}, тейк {plan.tp_note} · R:R {plan.rr:.1f} · {plan.trend}" if plan else "")
            + ("\n⚠️ Потенциал ограничен — вход со сжатым R:R, риск выше обычного" if plan and plan.fallback else "")
            + (f"\n🧠 Позиционирование ({plan.edge:+.0f}): {plan.edge_note}" if plan and plan.edge_note else "")
            + (f"\n🎯 Точка входа {qnote}" if qnote else "")
            + (" · по сигналу" if mode == "signal" else "")
            + (f"\nБезубыток: стоп → вход при {c.be_pct:g}% пути к тейку" if c.be else "")
            + (f"\n⚠️ Плечо ×{lev}: ликвидация около {90 / lev:.2f}% от входа — ближе стопа ({abs(float(sl) / entry - 1) * 100:.2f}%), стоп может не успеть сработать!" if 90 / lev < abs(float(sl) / entry - 1) * 100 else "")
        )

    # --- сопровождение позиций ---
    async def tick(self) -> None:
        if self.waiting and self.cfg.enabled and self.has_keys():
            await self._poll_waiting()
        if not self.trades or not self.has_keys():
            return
        pos = await self.positions()  # при ошибке API исключение уходит наверх: позицию «закрытой» не считаем
        now = time.time()
        for key, t in list(self.trades.items()):
            p = pos.get(t["sym"])
            if t.get("pending"):
                if p:  # лимитка исполнилась
                    t["pending"], t["ts"], t["gone"] = None, now, 0.0
                    with contextlib.suppress(ValueError, TypeError):
                        t["entry"] = float(p.get("avgPrice") or t["entry"])
                    await self.save_state()
                    self.funnel["вошли"] += 1
                    await self.notifier.send(f"✅ <b>{html.escape(key)}</b>: лимитный вход исполнен по {_fmt_price(t['entry'])}. Стоп {_fmt_price(t['sl'])} · Тейк {_fmt_price(t['tp'])}.")
                else:
                    await self._check_pending(key, t, now)
                    continue
            if p:
                t["gone"] = 0.0
                await self._manage(key, t, p)
            elif now - t["ts"] > 10:
                await self._finish(key, t, now)

    async def _cancel_pending(self, key: str, t: dict) -> bool:
        """Снимает неисполненную лимитку. True — заявки больше нет и позиции по ней нет (сделка отменена)."""
        with contextlib.suppress(TradeError):
            await self._call("POST", "/v5/order/cancel", {"category": "linear", "symbol": t["sym"], "orderLinkId": t["pending"]}, ok_codes=(110001,))
        if t["sym"] in await self.positions():  # успела исполниться, пока снимали — дальше обычное сопровождение
            return False
        self.trades.pop(key, None)
        await self.save_state()
        return True

    async def _check_pending(self, key: str, t: dict, now: float) -> None:
        why = ""
        if now >= t.get("until", 0):
            why = "откат не случился за отведённое время"
        else:
            with contextlib.suppress(TradeError):
                last = await self.last_price(t["sym"])
                if (last >= t["tp"] or last <= t["sl"]) if t["buy"] else (last <= t["tp"] or last >= t["sl"]):
                    why = "цена ушла к цели/стопу, не дав входа — идея потеряла смысл"
        if why and await self._cancel_pending(key, t):
            self.funnel["лимитка отменена"] += 1
            await self.notifier.send(f"⌛ <b>{html.escape(key)}</b>: лимитный вход отменён — {why}.")

    async def _exit_now(self, key: str, t: dict, why: str, label: str) -> bool:
        """Закрыть позицию рыночным ордером по правилу бота (прибыль в USDT, время). Повторно не чаще раза в 20 с."""
        if time.time() - t.get("closing", 0) < 20:
            return True
        t["closing"] = time.time()
        t["reason"] = label
        try:
            if not await self.close_position(key):
                return False
        except TradeError as e:
            t["closing"] = 0
            logger.warning(f"Закрытие {key} ({label}): {e}")
            return False
        await self.save_state()
        await self.notifier.send(f"{why} — <b>{html.escape(key)}</b>: закрываю по рынку.")
        return True

    async def _set_sl(self, key: str, t: dict, new_sl: Decimal) -> bool:
        try:
            await self._call("POST", "/v5/position/trading-stop", {
                "category": "linear", "symbol": t["sym"], "tpslMode": "Full", "stopLoss": dnum(new_sl), "slTriggerBy": "LastPrice", "positionIdx": 0,
            }, ok_codes=(34040,))
        except TradeError as e:
            logger.warning(f"Перенос стопа {key}: {e}")
            return False
        t["sl"] = float(new_sl)
        return True

    async def _manage(self, key: str, t: dict, p: dict) -> None:
        c = self.cfg
        with contextlib.suppress(ValueError, TypeError):
            if float(p.get("avgPrice") or 0) > 0 and not t["be_done"]:
                t["entry"] = float(p["avgPrice"])
        # --- выходы по правилам бота: прибыль в USDT и время в позиции ---
        upnl = None
        with contextlib.suppress(ValueError, TypeError):
            upnl = float(p.get("unrealisedPnl")) if p.get("unrealisedPnl") not in (None, "") else None
        if c.take_usdt > 0 and upnl is not None and upnl >= c.take_usdt:
            if await self._exit_now(key, t, f"💰 Прибыль {upnl:+.2f} USDT ≥ {c.take_usdt:g}", "по сумме прибыли"):
                return
        if c.max_hold_h > 0 and time.time() - t["ts"] >= c.max_hold_h * 3600:
            if await self._exit_now(key, t, f"⏱ Позиция висит дольше {c.max_hold_h:g} ч", "по времени"):
                return
        mark = float(p.get("markPrice") or 0)
        entry, tp, d = t["entry"], t["tp"], (1 if t["buy"] else -1)
        total = abs(tp - entry)
        if mark <= 0 or total <= 0:
            return
        progress = (mark - entry) * d / total
        # --- безубыток ---
        if c.be and not t["be_done"] and progress >= c.be_pct / 100:
            info = await self.instrument(t["sym"])
            new_sl = quant(entry * (1 + d * c.be_offset_pct / 100), info["tick"], ROUND_HALF_UP)
            cur = float(p.get("stopLoss") or 0) or t["sl"]
            better = float(new_sl) > cur if t["buy"] else float(new_sl) < cur
            if not better:
                t["be_done"] = True
                await self.save_state()
            elif (mark - float(new_sl)) * d > mark * 0.0005:  # иначе цена слишком близко к стопу — биржа отклонит, попробуем позже
                if await self._set_sl(key, t, new_sl):
                    t["be_done"] = True
                    await self.save_state()
                    await self.notifier.send(f"🔒 <b>{html.escape(key)}</b>: стоп перенесён в безубыток ({_fmt_price(float(new_sl))}). Тейк прежний ({_fmt_price(tp)}).")
        # --- трейлинг: после порога стоп тянется за ценой на trail_pct от пика ---
        if c.trail_pct > 0 and progress >= c.be_pct / 100:
            peak = max(t.get("peak", mark), mark) if t["buy"] else min(t.get("peak", mark), mark)
            t["peak"] = peak
            info = await self.instrument(t["sym"])
            new_sl = quant(peak * (1 - d * c.trail_pct / 100), info["tick"], ROUND_HALF_UP)
            cur = float(p.get("stopLoss") or 0) or t["sl"]
            gain = (float(new_sl) - cur) * d
            if gain > cur * c.trail_pct / 400 and (mark - float(new_sl)) * d > mark * 0.0005:  # сдвигаем не чаще, чем стоит (≥ ¼ дистанции трейлинга)
                if await self._set_sl(key, t, new_sl):
                    t["be_done"] = True
                    await self.save_state()
                    await self.notifier.send(f"📈 <b>{html.escape(key)}</b>: трейлинг-стоп → {_fmt_price(float(new_sl))}")

    async def _finish(self, key: str, t: dict, now: float) -> None:
        """Позиции на бирже нет -> закрылась по стопу/тейку/вручную. Забираем PnL."""
        pnl, exit_px = None, 0.0
        try:
            data = await self._call("GET", "/v5/position/closed-pnl", {"category": "linear", "symbol": t["sym"], "limit": "10"})
            recs = [r for r in (data.get("result") or {}).get("list") or [] if int(r.get("updatedTime") or r.get("createdTime") or 0) >= int(t["ts"] * 1000) - 5000]
            if recs:
                pnl = sum(float(r.get("closedPnl") or 0) for r in recs)
                exit_px = float(recs[0].get("avgExitPrice") or 0)
        except TradeError as e:
            logger.warning(f"closed-pnl {key}: {e}")
        if pnl is None and not t.get("gone"):
            t["gone"] = now  # PnL на бирже появляется с задержкой — подождём ещё
            return
        if pnl is None and now - t["gone"] < 25:
            return
        self.trades.pop(key, None)
        d = self._daily()
        halt = False
        if pnl is not None:
            d["pnl"] += pnl
            d["n"] += 1
            d["wins"] += 1 if pnl > 0 else 0
            if pnl > t["size"] * 0.004:
                self.streak = 0
            elif pnl < -t["size"] * 0.004:
                self.streak += 1
                halt = self.cfg.max_losses_row > 0 and self.streak >= self.cfg.max_losses_row and self.cfg.enabled
        await self.save_state()
        if halt:
            self.cfg.enabled = False
            await self.save_cfg()
            await self.notifier.send(f"🛑 <b>{self.streak} стопа подряд — автоторговля выключена.</b> Это защита: рынок сейчас не подходит под логику. Включите вручную в /trade, когда решите продолжить.")
        if pnl is None:
            return await self.notifier.send(f"ℹ️ <b>{html.escape(key)}</b>: позиция закрыта (PnL получить не удалось).")
        how = t.get("reason") or ("тейк" if exit_px and abs(exit_px - t["tp"]) / t["tp"] < 0.002 else "в безубыток" if t["be_done"] and abs(pnl) < t["size"] * 0.004 else "стоп" if pnl < 0 else "закрыта")
        await self.notifier.send(
            f"{'✅' if pnl > 0 else '❌' if pnl < 0 else '➖'} <b>{html.escape(key)}</b> закрыта ({how}): {pnl:+.2f} USDT\n"
            f"Сегодня: {d['pnl']:+.2f} USDT · сделок {d['n']} (в плюс {d['wins']})"
        )

    async def close_position(self, key: str) -> bool:
        t = self.trades.get(key)
        if not t:
            return False
        if t.get("pending"):
            return await self._cancel_pending(key, t)
        pos = (await self.positions()).get(t["sym"])
        if not pos:
            return False
        await self._call("POST", "/v5/order/create", {
            "category": "linear", "symbol": t["sym"], "side": "Sell" if t["buy"] else "Buy", "orderType": "Market",
            "qty": str(pos["size"]), "reduceOnly": True, "positionIdx": 0,
        })
        return True

    async def close_all(self) -> int:
        n = 0
        self.waiting.clear()
        for key in list(self.trades):
            try:
                n += 1 if await self.close_position(key) else 0
            except TradeError as e:
                await self.notifier.send(f"⚠️ Не удалось закрыть {html.escape(key)}: {html.escape(str(e))}")
        return n

    # --- тексты ---
    def status_text(self) -> str:
        c, d = self.cfg, self._daily()
        mode = ("🟢 ВКЛ" if c.enabled else "⚪ выключена") + f" · {'🔴 LIVE' if c.env == 'live' else 'TESTNET'}"
        keys = f"✅ {self.masked()}" if self.has_keys() else "❌ не заданы"
        margin = c.size_usdt / max(1, c.leverage)
        exits = f"АВТО: на каждую сделку бот считает потенциал по структуре 15м/1ч/4ч (стоп за опорой, тейк перед сопротивлением, R:R ≥ {c.min_rr:g})" if c.levels == "analysis" else f"стоп −{c.sl_pct:g}% · тейк +{c.tp_pct:g}%"
        be = f"вкл: при {c.be_pct:g}% пути к тейку стоп → вход +{c.be_offset_pct:g}%" if c.be else "выкл"
        dirs = {"both": "лонг и шорт", "long": "только лонг", "short": "только шорт"}[c.direction]
        loss = f"{c.max_daily_loss:g} USDT" if c.max_daily_loss > 0 else "нет"
        lines = [
            "<b>🤖 Автоторговля Bybit</b>",
            f"├ Режим: {mode}",
            f"├ Ключи ({c.env}): {keys}",
            f"├ Объём: {c.size_usdt:g} USDT · плечо " + ("МАКСИМАЛЬНОЕ для монеты" if c.lev_max else f"×{c.leverage} (маржа ≈ {margin:.2f})"),
            f"├ Выход: {exits}",
            f"├ Безубыток: {be}",
            f"├ Лимиты: " + ("ТОЛЬКО ОДНА сделка за раз" if c.single else f"≤{c.max_positions} поз.") + f" · дневной убыток: {loss}",
            f"├ Фильтр: " + (f"уверенность ≥ {c.min_conf}%" if getattr(self.s, "use_confidence", True) else "без порога уверенности (решает анализ)") + f" · {dirs} · тренд-фильтр " + ("вкл" if c.trend_filter else "выкл") + " · позиционирование " + ("вкл" if c.edge_filter else "выкл") + (" (+Coinalyze)" if c.edge_filter and c.coinalyze and self.ca else "") + f" · стоп-серия: " + (f"{c.max_losses_row}" if c.max_losses_row else "выкл") + (f" (сейчас {self.streak})" if self.streak else ""),
            f"└ Сегодня: {d['pnl']:+.2f} USDT · сделок {d['n']} · открыто {len(self.trades)}",
        ]
        lines.insert(4, "├ Вход: " + (f"лимитка на откате (ждём до {c.retest_minutes} мин)" if c.entry_mode == "retest" else f"по подтверждению: 5m-свечи+объём, оценка ≥ {c.entry_q}/10, ждём до {c.retest_minutes} мин" if c.entry_mode == "confirm" else "рынком сразу после сигнала"))
        extra = [x for x in (f"прибыль ≥ {c.take_usdt:g} USDT" if c.take_usdt > 0 else "", f"время ≤ {c.max_hold_h:g} ч" if c.max_hold_h > 0 else "", f"трейлинг {c.trail_pct:g}%" if c.trail_pct > 0 else "") if x]
        if extra:
            lines.append("<i>Доп. выходы: " + " · ".join(extra) + "</i>")
        if self.funnel:
            lines.append("<i>С запуска: " + " · ".join(f"{k} {v}" for k, v in self.funnel.items()) + "</i>")
        if self.last_skip:
            lines.append(f"<i>Последний пропуск: {html.escape(self.last_skip)}</i>")
        if self.last_error:
            lines.append(f"<i>Последняя ошибка: {html.escape(self.last_error[:160])}</i>")
        return "\n".join(lines)

    async def deriv_text(self, sym: str) -> str:
        """Сводка деривативов по монете (команда /deriv): что видит фильтр позиционирования."""
        sym = sym.upper()
        sym = sym if sym.endswith("USDT") else sym + "USDT"
        if not self.ca:
            return "Coinalyze не настроен (нет ключа)."
        try:
            snap = await self.ca.snapshot(sym, force=True)
        except CoinalyzeError as e:
            return f"⚠️ Coinalyze: {html.escape(str(e))}"
        if not snap:
            return f"Нет данных Coinalyze по {html.escape(sym)} (монета не найдена среди USDT-перпетуалов Binance/Bybit/OKX)."
        out = [f"<b>📊 Деривативы {html.escape(sym)}</b> · биржи: {', '.join(snap['exchanges'])}"]
        if snap.get("funding_by"):
            out.append("Фандинг: " + " · ".join(f"{k} {v * 100:+.4f}%" for k, v in snap["funding_by"].items()))
        oi = snap.get("oi") or []
        if oi:
            out.append(f"Открытый интерес: {_fmt_usd(oi[0])}" + (f" ({(oi[0] / oi[6] - 1) * 100:+.1f}% за 6ч)" if len(oi) >= 7 and oi[6] > 0 else ""))
        if snap.get("liq") is not None:
            out.append(f"Ликвидации за 1ч: лонги {_fmt_usd(snap['liq'][0])} · шорты {_fmt_usd(snap['liq'][1])}")
        if snap.get("ls") is not None:
            out.append(f"Лонги/шорты (аккаунты): {snap['ls']:.2f}")
        f = snap.get("funding")
        for buy, name in ((True, "LONG"), (False, "SHORT")):
            sc, notes = edge_score(buy, f, oi, [], [], True, None, snap.get("liq"), 150_000.0, snap.get("ls"))
            out.append(f"{'🟢' if buy else '🔴'} {name}: {sc:+.0f}" + (" — " + "; ".join(notes) if notes else " — нейтрально"))
        return "\n".join(out)

    async def positions_text(self) -> str:
        if not self.trades:
            return "📋 Открытых позиций бота нет."
        try:
            pos = await self.positions()
        except TradeError as e:
            return f"⚠️ {html.escape(str(e))}"
        out = ["<b>📋 Позиции бота</b>"]
        for key, t in self.trades.items():
            p = pos.get(t["sym"]) or {}
            upnl = p.get("unrealisedPnl")
            out.append(
                f"{'🟢' if t['buy'] else '🔴'} <b>{html.escape(key)}</b> {'LONG' if t['buy'] else 'SHORT'} · вход {_fmt_price(t['entry'])} · "
                f"стоп {_fmt_price(t['sl'])}{' (БУ)' if t['be_done'] else ''} · тейк {_fmt_price(t['tp'])}"
                + (" · ⏳ ждёт лимитный вход" if t.get("pending") else f" · PnL {float(upnl):+.2f}" if upnl not in (None, "") else " · на бирже не найдена")
            )
        return "\n".join(out)


def bybit_sign(secret: str, ts: str, key: str, recv: str, payload: str) -> str:
    return hmac.new(secret.encode(), (ts + key + recv + payload).encode(), hashlib.sha256).hexdigest()


# =============================================================================
# 8. ПРИЛОЖЕНИЕ: СВЯЗКА КОМПОНЕНТОВ
# =============================================================================

class App:
    def __init__(self, s: Settings) -> None:
        self.s = s
        self.queue: asyncio.Queue = asyncio.Queue(maxsize=s.queue_maxsize)
        self.storage = Storage(s.db_path)
        self.manager = CandleManager(s)
        self.engine = SignalEngine(s)
        self.notifier = TelegramService(s)
        self.universe = Universe(s)
        self.alerts = AlertService(s, self.storage, self.notifier, self.universe, self.engine)
        self.trader = BybitTrader(s, self.storage, self.notifier)
        self.alerts.on_release = self.trader.submit
        self.connectors = build_connectors(s, self.queue)
        self.started_mono = time.monotonic()
        self.candles_closed = 0
        self.warm_info = "Прогрев из БД: не выполнялся"
        self._bad_since: dict[str, float] = {}
        self._notified_bad: set[str] = set()
        self._rank_down_notified = False
        self.notifier.bind(self)

    # --- сохранённое состояние ---
    async def load_state(self) -> None:
        """Пользовательские пороги и привязка чата из БД."""
        try:
            raw = await self.storage.kv_get(OVERRIDE_KEY)
            if raw:
                n = apply_overrides(self.s, orjson.loads(raw))
                logger.info(f"Применены сохранённые пороги/фильтры ({n})")
        except Exception:
            logger.exception("Не удалось загрузить сохранённые пороги — использую значения по умолчанию")
        try:
            raw = await self.storage.kv_get("perf")
            if raw:
                self.alerts.perf = {k: [int(v[0]), int(v[1])] for k, v in orjson.loads(raw).items()}
                self.alerts.apply_mult()
        except Exception:
            logger.exception("Не удалось загрузить итоги идей")
        await self.trader.load()
        try:
            await self.notifier.load_binding(self.storage)
        except Exception:
            logger.exception("Не удалось загрузить привязку чата")

    async def save_perf(self) -> None:
        if self.alerts.perf_dirty:
            self.alerts.perf_dirty = False
            with contextlib.suppress(Exception):
                await self.storage.kv_set("perf", orjson.dumps(self.alerts.perf).decode())

    async def save_overrides(self) -> None:
        try:
            await self.storage.kv_set(OVERRIDE_KEY, orjson.dumps(settings_overrides(self.s)).decode())
        except Exception:
            logger.exception("Не удалось сохранить пороги/фильтры")

    # --- вселенная монет (топ роста за 24 ч) ---
    def sync_connectors(self) -> None:
        """Каждой бирже — только те монеты из набора, которые на ней торгуются."""
        u = self.universe
        for c in self.connectors:
            avail = u.available.get(c.name)
            syms = u.members if (u.static or avail is None) else (u.members & avail)
            c.set_symbols(syms)

    async def init_universe(self) -> None:
        """Стартовый набор монет: свежий рейтинг с бирж -> иначе кэш из БД -> иначе ждём (цикл повторит)."""
        u = self.universe
        if u.static:
            change: Optional[UniverseChange] = UniverseChange(entered=sorted(u.members))
        else:
            change = None
            try:
                change = await u.refresh()
            except Exception:
                logger.exception("Не удалось получить рейтинг роста")
            if change is None:
                try:
                    raw = await self.storage.kv_get("universe")
                    change = u.restore(orjson.loads(raw)) if raw else None
                    if change is not None:
                        logger.warning("Рейтинг с бирж недоступен — использую сохранённый (кэш из БД)")
                except Exception:
                    logger.exception("Не удалось прочитать кэш рейтинга")
            if change is None:
                logger.warning(f"Рейтинг роста пока недоступен ({'; '.join(f'{k}: {v}' for k, v in u.errors.items()) or 'нет ответа'}). Повторяю каждые {self.s.rank_refresh_seconds:g} с")
                self.warm_info = "Прогрев из БД: ждём рейтинг"
                return
        await self.apply_universe(change, initial=True)

    async def apply_universe(self, change: UniverseChange, initial: bool = False) -> None:
        u = self.universe
        for sym in change.left:
            self.manager.drop_symbol(sym)
            self.engine.drop_symbol(sym)
            self.alerts.forget(sym)
        if change.entered:
            await self.warmup(change.entered)
        self.sync_connectors()
        if not u.static:
            with contextlib.suppress(Exception):
                await self.storage.kv_set("universe", orjson.dumps(u.dump()).decode())
        if change.entered or change.left:
            logger.info(f"Состав монет: +{','.join(change.entered) or '—'} −{','.join(change.left) or '—'}; всего {len(u.members)}")
        if initial or not self.s.notify_universe_changes or u.static:
            return
        parts: list[str] = []
        if change.entered:
            items = []
            for sym in change.entered:
                r = u.top.get(sym)
                items.append(f"<b>{html.escape(sym)}</b>" + (f" #{r.rank} ({r.pct:+.1f}%)" if r else ""))
            parts.append(f"📈 Вошли в топ-{self.s.top_n} роста: " + ", ".join(items))
        if change.left:
            parts.append(f"📉 Вышли из наблюдения: " + ", ".join(html.escape(x) for x in change.left))
        if parts:
            await self.notifier.send("\n".join(parts) + "\n<i>Новым монетам нужно ~30 минут накопить историю для детекторов.</i>")

    async def universe_loop(self) -> None:
        u = self.universe
        if u.static:
            return
        while True:
            with contextlib.suppress(asyncio.TimeoutError):
                await asyncio.wait_for(u.refresh_event.wait(), timeout=self.s.rank_refresh_seconds)
            u.refresh_event.clear()
            try:
                change = await u.refresh()
                if change is None:
                    if u.fail_streak == 5 and not self._rank_down_notified:
                        self._rank_down_notified = True
                        await self.notifier.send("⚠️ Не удаётся получить рейтинг роста с бирж. Работаю по последнему известному составу, пробую снова.")
                    logger.warning(f"Рейтинг не обновился ({u.fail_streak}): {u.errors}")
                    continue
                if self._rank_down_notified:
                    self._rank_down_notified = False
                    await self.notifier.send("✅ Рейтинг роста снова доступен.")
                await self.apply_universe(change)
            except Exception:
                logger.exception("Ошибка обновления рейтинга")

    # --- прогрев ---
    async def warmup(self, symbols: Optional[list[str]] = None) -> None:
        """Подтягивает последние свечи из БД: детекторы и CVD продолжают с места остановки."""
        s = self.s
        if s.warmup_candles <= 0:
            self.warm_info = "Прогрев из БД: выключен"
            return
        syms = list(symbols) if symbols is not None else sorted(self.universe.members)
        series_ex = list(s.exchanges) + (["ALL"] if s.aggregate_all else [])
        keys = [(ex, sym, tf) for ex in series_ex for sym in syms for tf in s.timeframes]
        try:
            data = await self.storage.history(keys, s.warmup_candles)
        except Exception:
            logger.exception("Прогрев из БД не удался — стартуем с чистого листа")
            self.warm_info = "Прогрев из БД: ошибка"
            return
        now_ms = int(time.time() * 1000)
        gap_ms = s.warmup_max_gap_minutes * 60_000
        warmed = stale = 0
        for key, rows in data.items():
            ex, sym, tf = key
            tf_ms = s.timeframes[tf]
            last_open = rows[-1][0]
            if now_ms - (last_open + tf_ms) > gap_ms:
                stale += 1  # слишком давний разрыв: CVD и история потеряли бы смысл
                continue
            ref = self.universe.ref_price.get(sym) or rows[-1][4]
            step = s.step_for(sym, ref)
            hist = self.engine.hist[key]
            for open_ts, o, h, lo, c, vol, bv, sv, delta, cvd, poc, trades in rows:
                hist.append(Candle(
                    exchange=ex, symbol=sym, tf=tf, open_ts=open_ts, close_ts=open_ts + tf_ms,
                    open=o, high=h, low=lo, close=c, volume=vol, buy_volume=bv, sell_volume=sv,
                    delta=delta, cvd=cvd, poc=poc, buy_sell_ratio=(bv / sv) if sv else None,
                    trades=trades, step=step, clusters=[],
                ))
            self.manager.seed(key, rows[-1][9], last_open, ref)
            warmed += 1
        self.warm_info = f"Прогрев из БД: {warmed} серий из {len(keys)}" + (f" ({stale} устарели)" if stale else "")
        logger.info(self.warm_info)

    # --- обработка ---
    def on_candles(self, candles: list[Candle]) -> None:
        for c in candles:
            self.candles_closed += 1
            self.storage.add_candle(c)
            self.alerts.on_candle(c)
            self.alerts.add(self.engine.on_candle(c))

    def process_trade(self, t: dict) -> None:
        u = self.universe
        sym = t["symbol"]
        if sym not in u.members:  # монета уже вышла из рейтинга (поздняя сделка из очереди)
            return
        ref = u.ref_price.get(sym)
        if ref:
            r = self.s.price_guard_ratio
            if not (ref / r <= t["price"] <= ref * r):  # другой масштаб контракта (например, 1000PEPE vs PEPE)
                u.guard_rejects += 1
                k = (t["exchange"], sym)
                if k not in u.guard_logged:
                    u.guard_logged.add(k)
                    logger.warning(f"[{t['exchange']}] {sym}: цена {t['price']:g} сильно отличается от рейтинговой {ref:g} — сделки игнорируются (другой масштаб контракта?)")
                return
        self.on_candles(self.manager.on_trade(t, ref))

    # --- тексты для команд ---
    def top_text(self, n: Optional[int] = None) -> str:
        u, s = self.universe, self.s
        if u.static:
            return "Режим фиксированного списка: " + ", ".join(s.symbols)
        if not u.ranked:
            return "Рейтинг ещё не получен — подождите минуту (источники: " + ", ".join(s.rank_sources) + ")."
        n = max(1, min(n or s.top_n, len(u.ranked)))
        age = int(time.monotonic() - u.updated_mono)
        tf = min(s.timeframes, key=_tf_seconds)
        lines = [f"<b>Топ роста за 24 ч</b> · источник: {html.escape(u.source)} · обновлено {age} с назад"]
        for r in u.ranked[:n]:
            warm = len(self.engine.hist.get(("ALL" if s.aggregate_all else s.exchanges[0], r.symbol, tf), ()))
            ready = "✅" if warm >= s.delta_sigma_window_m else f"⏳{warm}/{s.delta_sigma_window_m}"
            zone = "" if r.rank <= s.top_n else " · наблюдение"
            lines.append(
                f"{r.rank}. <b>{html.escape(r.symbol)}</b> {r.pct:+.1f}% · оборот {_fmt_usd(r.quote_vol)} · {ready}{zone}"
            )
        lines.append("✅ — детекторы прогреты, ⏳ — копится история свечей. «наблюдение» — данные идут, алерты не шлются.")
        return "\n".join(lines)

    def status_text(self) -> str:
        up = int(time.monotonic() - self.started_mono)
        h, rem = divmod(up, 3600)
        m, sec = divmod(rem, 60)
        u, s = self.universe, self.s
        state = "⏸ пауза алертов" if self.alerts.paused else "▶️ работает"
        lines = [f"<b>Статус:</b> {state}", f"Аптайм: {h}ч {m}м {sec}с"]
        if u.static:
            lines.append(f"Монеты: фиксированный список ({len(u.members)})")
        else:
            age = f"{int(time.monotonic() - u.updated_mono)} с назад" if u.updated_mono else "ещё нет"
            lines.append(
                f"Монеты: топ-{s.top_n} роста за 24 ч · в работе {len(u.members)} · рейтинг: {html.escape(u.source or '—')}, обновлён {age}"
            )
            if u.errors:
                lines.append("Ошибки источников: " + html.escape("; ".join(f"{k}: {v[:60]}" for k, v in u.errors.items())))
        lines.append("<b>Потоки:</b>")
        now = time.monotonic()
        for c in self.connectors:
            st = c.stats
            age = f"{now - st.last_trade_mono:.1f}с назад" if st.last_trade_mono else "нет данных"
            lines.append(
                f"{'🟢' if st.connected else '🔴'} {html.escape(c.label)}: монет {len(c.active)}/{len(c.desired)}, сделок {st.trades}, "
                f"последняя {age}, реконнектов {st.reconnects}"
                + (f", потеряно {st.dropped}" if st.dropped else "")
            )
        filt = f"сила ≥ {s.min_strength}"
        if s.muted_types:
            filt += "; отключены: " + ", ".join(SIGNAL_TITLES.get(t, t) for t in sorted(s.muted_types))
        lines += [
            f"Свечей закрыто: {self.candles_closed}",
            f"Сигналов найдено: {self.alerts.detected}, алертов отправлено: {self.alerts.alerts_sent}",
            f"Идеи: в работе {len(self.alerts.active)}, ждут подтверждения {len(self.alerts.setups)}; не подтвердились {self.alerts.unconfirmed}, поздно {self.alerts.late}, противоречий {self.alerts.conflicts}, заблокировано {self.alerts.suppressed}",
            f"Фильтры: уверенность ≥ {s.min_confidence}%, {filt} (отсеяно ситуаций: {self.alerts.filtered}, вне топа: {self.alerts.filtered_rank})",
            f"Опоздавших сделок отброшено: {self.manager.late_dropped}"
            + (f"; чужой масштаб цены: {u.guard_rejects}" if u.guard_rejects else ""),
            f"Очередь: {self.queue.qsize()}",
            self.warm_info,
        ]
        return "\n".join(lines)

    def footprint_text(self, args: str) -> str:
        s, u = self.s, self.universe
        tf = min(s.timeframes, key=_tf_seconds)
        ex = "ALL" if s.aggregate_all else s.exchanges[0]
        known = sorted(u.members)
        symbol = None
        for r in u.ranked:  # по умолчанию — лучшая по рейтингу монета, у которой уже есть свечи
            if r.symbol in u.members and self.engine.hist.get((ex, r.symbol, tf)):
                symbol = r.symbol
                break
        symbol = symbol or (known[0] if known else None)
        for tok in args.split():
            up, low = tok.upper(), tok.lower()
            if up in u.members:
                symbol = up
            elif up + "USDT" in u.members:
                symbol = up + "USDT"
            elif low in s.timeframes:
                tf = low
            elif low == "all" and s.aggregate_all:
                ex = "ALL"
            elif low in s.exchanges:
                ex = low
            else:
                exs = (["all"] if s.aggregate_all else []) + s.exchanges
                return (f"⚠️ Не понял «{html.escape(tok)}».\n"
                        f"Монеты сейчас: {', '.join(known[:30]) or 'пока нет'}\nТаймфреймы: {', '.join(s.timeframes)}\n"
                        f"Биржи: {', '.join(exs)}\nПример: <code>/footprint {symbol or 'PEPEUSDT'} 5m</code>")
        if symbol is None:
            return "Список монет пока пуст — дождитесь рейтинга (/top)."
        hist = self.engine.hist.get((ex, symbol, tf))
        candle = next((x for x in reversed(hist) if x.clusters), None) if hist else None
        if candle is None:
            return "Пока нет закрытых свечей по этой серии (после запуска нужно дождаться закрытия свечи)."
        return render_footprint(candle)

    async def stats_text(self, hours: float) -> str:
        s = self.s
        since = int((time.time() - hours * 3600) * 1000)
        market_ex = "ALL" if s.aggregate_all else s.exchanges[0]
        tf = min(s.timeframes, key=_tf_seconds)
        sig, mk = await self.storage.stats(since, market_ex, tf)
        lines = [f"<b>Статистика за {hours:g} ч</b>", self.alerts.perf_text()]
        where = "все биржи" if market_ex == "ALL" else market_ex
        if mk:
            lines.append(f"<b>Рынок</b> ({where}, свечи {_tf_ru(tf)}, топ по обороту)")
            for sym, vol, delta, n, usd in mk:
                lines.append(f"• {html.escape(str(sym))}: оборот {_fmt_usd(usd or 0.0)} · Δ {_q(delta or 0.0, True)} · свечей {n}")
        else:
            lines.append("Свечей за этот период в БД нет.")
        lines.append("<b>Сигналы</b> (уникальные ситуации)")
        per: dict[str, dict[str, int]] = {}
        for t, d, n in sig:
            per.setdefault(t, {"bull": 0, "bear": 0})[d] = n
        if not per:
            lines.append("Сигналов не было.")
        for t, v in per.items():
            lines.append(f"• {SIGNAL_TITLES.get(t, t)}: 🟢 {v['bull']} · 🔴 {v['bear']}")
        return "\n".join(lines)

    # --- фоновые циклы ---
    async def consume(self) -> None:
        q = self.queue
        while True:
            batch = [await q.get()]
            while len(batch) < 2000:
                try:
                    batch.append(q.get_nowait())
                except asyncio.QueueEmpty:
                    break
            for t in batch:
                try:
                    self.process_trade(t)
                except Exception:
                    logger.exception("Ошибка обработки сделки")
            await asyncio.sleep(0)  # не душим event loop при всплесках

    async def _periodic(self, name: str, interval: float, fn) -> None:
        while True:
            try:
                await asyncio.sleep(interval)
                await fn()
            except Exception:
                logger.exception(f"Ошибка в цикле {name}")

    async def _sweep(self) -> None:
        self.on_candles(self.manager.sweep(int(time.time() * 1000)))

    async def watchdog(self) -> None:
        """Следит за потоками: если поток молчит/оборван дольше порога — сообщает в Telegram, потом сообщает о восстановлении."""
        now = time.monotonic()
        for c in self.connectors:
            st, label = c.stats, c.label
            ref = st.last_trade_mono or self.started_mono
            # без монет в работе молчание потока — норма (например, ждём рейтинг)
            bad = bool(c.desired) and ((not st.connected) or (now - ref > self.s.feed_stale_seconds))
            if bad:
                since = self._bad_since.setdefault(label, now)
                if label not in self._notified_bad and now - since >= self.s.feed_alert_after_seconds:
                    self._notified_bad.add(label)
                    reason = "нет соединения" if not st.connected else f"нет сделок {now - ref:.0f} с"
                    logger.warning(f"[{label}] поток недоступен: {reason}")
                    await self.notifier.send(f"⚠️ <b>Поток {html.escape(label)}</b>: {reason}. Бот переподключается автоматически.")
            else:
                self._bad_since.pop(label, None)
                if label in self._notified_bad:
                    self._notified_bad.discard(label)
                    logger.info(f"[{label}] поток восстановлен")
                    await self.notifier.send(f"✅ Поток {html.escape(label)} восстановлен.")

    async def on_start(self) -> None:
        """Сообщение в Telegram о запуске (если чат уже привязан)."""
        if not self.s.startup_message:
            return
        try:
            await asyncio.sleep(3)
            if self.notifier.chat_id is None:
                return
            s, u = self.s, self.universe
            if u.static:
                coins = f"Символы: {', '.join(s.symbols)}"
            elif u.ranked:
                top = ", ".join(f"{r.symbol[:-4]} {r.pct:+.0f}%" for r in u.ranked[: min(s.top_n, 8)])
                coins = f"Топ-{s.top_n} роста за 24 ч (в работе {len(u.members)}): {top}…"
            else:
                coins = f"Топ-{s.top_n} роста за 24 ч: рейтинг ещё загружается"
            await self.notifier.send(
                "🚀 <b>Бот запущен</b>\n"
                f"Биржи: {', '.join(s.exchanges)}\n{coins}\n"
                f"Таймфреймы: {', '.join(_tf_ru(t) for t in s.timeframes)}\n"
                f"{self.warm_info}\n"
                + (f"🤖 Автоторговля: ВКЛ ({self.trader.cfg.env})\n" if self.trader.cfg.enabled else "")
                + "Команды: /trade · /top · /status · /guide · /set"
            )
        except Exception:
            logger.exception("Не удалось отправить стартовое сообщение")


# =============================================================================
# 9. ЛОГИ, MAIN, ТОЧКА ВХОДА
# =============================================================================

def setup_logging(log_file: str) -> None:
    for stream in (sys.stdout, sys.stderr):
        with contextlib.suppress(Exception):
            stream.reconfigure(encoding="utf-8", errors="replace")
    logger.remove()
    logger.add(sys.stderr, level="INFO", format="{time:HH:mm:ss} | {level: <7} | {message}")
    logger.add(log_file, level="INFO", rotation="10 MB", retention=5, encoding="utf-8")


def _single_instance(port: int) -> Optional[socket.socket]:
    """Не даёт запустить второй экземпляр на этом компьютере (иначе Telegram: «Conflict: terminated by other getUpdates request»)."""
    sk = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        sk.bind(("127.0.0.1", port))
        sk.listen(1)
        return sk
    except OSError:
        sk.close()
        return None


async def main() -> None:
    s = Settings()
    setup_logging(s.log_file)
    guard = _single_instance(s.instance_port)
    if guard is None:
        logger.error("Бот уже запущен в другом окне этого компьютера. Закройте ВСЕ окна с ботом (или завершите python в диспетчере задач) и запустите один раз.")
        print("\nОшибка: второй экземпляр. Закройте старые окна бота и повторите.")
        return
    what = f"топ-{s.top_n} роста за 24 ч (запас +{s.exit_buffer})" if s.universe_mode == "gainers" else f"список {s.symbols}"
    logger.info(f"Старт. Биржи: {s.exchanges}; монеты: {what}; ТФ: {list(s.timeframes)}; БД: {s.db_path}")
    app = App(s)
    try:
        await app.storage.init()
    except Exception as e:
        raise RuntimeError(
            f"Не удалось открыть базу {s.db_path}: {e}\n"
            "Возможно, бот уже запущен в другом окне (файл DuckDB открыт одним процессом) — закройте его и повторите."
        ) from e
    await app.load_state()
    await app.init_universe()

    tasks: list[asyncio.Task] = []

    def spawn(coro, name: str) -> None:
        tasks.append(asyncio.create_task(coro, name=name))

    for c in app.connectors:
        spawn(c.run(), f"conn-{c.label}")
    spawn(app.consume(), "consume")
    spawn(app.universe_loop(), "universe")
    spawn(app._periodic("sweep", 1.0, app._sweep), "sweep")
    spawn(app._periodic("db-flush", s.db_flush_seconds, app.storage.flush), "db-flush")
    spawn(app._periodic("alerts", s.alert_flush_seconds, app.alerts.flush), "alerts")
    spawn(app._periodic("watchdog", s.watchdog_interval, app.watchdog), "watchdog")
    spawn(app._periodic("perf", 60.0, app.save_perf), "perf")
    spawn(app._periodic("trade", 5.0, app.trader.tick), "trade")
    app.trader.liq.symbols_fn = lambda: {exchange_symbol("bybit", x) for x in app.universe.members}
    if s.liquidation_feed:
        spawn(app.trader.liq.run(), "liquidations")
    if s.binance_liq:
        spawn(app.trader.liq.run_binance(), "liquidations-binance")
    app.trader.book.symbols_fn = lambda: {exchange_symbol("bybit", x) for x in app.universe.top}
    if s.book_feed:
        spawn(app.trader.book.run(), "orderbook")
    if app.notifier.enabled:
        spawn(app.notifier.run_polling(), "telegram")
        spawn(app.on_start(), "on-start")

    try:
        await asyncio.gather(*tasks)
    finally:
        logger.info("Остановка: закрываю соединения и сбрасываю буферы...")
        for t in tasks:
            t.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)  # WebSocket закрываются в finally коннекторов
        app.alerts.drain_to_storage()
        with contextlib.suppress(Exception):
            await app.save_perf()
        with contextlib.suppress(Exception):
            await app.storage.flush()
        with contextlib.suppress(Exception):
            await app.trader.close()
        with contextlib.suppress(Exception):
            await app.notifier.close()
        with contextlib.suppress(Exception):
            await app.storage.close()
        logger.info("Остановлено.")


def _raise_keyboard_interrupt(signum, frame) -> None:  # noqa: ARG001
    raise KeyboardInterrupt


if __name__ == "__main__":
    # SIGTERM (kill / systemd / docker stop) -> тот же путь, что и Ctrl+C. Без loop.add_signal_handler.
    with contextlib.suppress(ValueError, OSError, AttributeError):
        signal.signal(signal.SIGTERM, _raise_keyboard_interrupt)
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        print("Остановлено пользователем.")
    except Exception:
        # Полный traceback — в консоль и в crash.log; окно не закрывается, пока не нажмёте Enter.
        import traceback

        text = traceback.format_exc()
        with contextlib.suppress(Exception):
            Path("crash.log").write_text(text, encoding="utf-8")
        print("\n=== КРИТИЧЕСКАЯ ОШИБКА ===\n" + text)
        print("Текст ошибки сохранён в crash.log рядом со скриптом.")
        if sys.stdin and sys.stdin.isatty():
            with contextlib.suppress(Exception):
                input("Нажмите Enter для выхода...")
        sys.exit(1)
   