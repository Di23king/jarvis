import sys
import os
import re
import json
import math
import shutil
import subprocess
import webbrowser
import urllib.request
import urllib.error
import ipaddress
import queue
import tempfile
import threading
import time
import wave
import ctypes
import importlib.util
import sqlite3
import uuid
import difflib

from collections import deque
from datetime import datetime
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlparse
from modules.windows import get_running_processes
from modules.file_manager import search_files


import sounddevice as sd

from vosk import Model, KaldiRecognizer

# psutil нужен для системной информации (pip install psutil).
# Без него программа работает, но часть данных будет недоступна.
try:
    import psutil
except ImportError:
    psutil = None

from PySide6.QtCore import Qt, QThread, QObject, Signal, QTimer, QRectF, QPointF
from PySide6.QtGui import (
    QFont,
    QColor,
    QPainter,
    QPen,
    QBrush,
    QRadialGradient,
    QShortcut,
    QKeySequence
)
from PySide6.QtWidgets import (
    QApplication,
    QMainWindow,
    QWidget,
    QVBoxLayout,
    QHBoxLayout,
    QTextEdit,
    QLineEdit,
    QPushButton,
    QLabel,
    QFrame,
    QDialog,
    QListWidget,
    QListWidgetItem,
    QMessageBox,
    QInputDialog
)


# ==========================================
# НАСТРОЙКИ
# ==========================================

MODEL = "qwen3.5:4b"
OLLAMA_URL = "http://localhost:11434/api/chat"

VOSK_MODEL_PATH = "vosk-model-small-ru-0.22"
SAMPLE_RATE = 16000
MICROPHONE_NAME = "USB Condenser Microphone"

BASE_DIR = Path(__file__).resolve().parent

# --- Голос J.A.R.V.I.S. ---

# Включён ли голос при запуске программы
VOICE_ENABLED = True

# Файл голоса Piper (лежит в папке voices рядом с main.py)
# Чтобы сменить голос, замени имя файла, например на
# "voices/ru_RU-dmitri-medium.onnx"
PIPER_VOICE_FILE = "voices/ru_RU-denis-medium.onnx"

# Запасной вариант: отдельная программа piper.exe
PIPER_EXE = "piper/piper.exe"

# Пауза после речи, чтобы микрофон не поймал «хвост» голоса
SPEECH_TAIL_PAUSE = 0.5

# Сколько последних сообщений помнит Qwen
MAX_HISTORY_MESSAGES = 32

# Размер контекста Ollama в токенах. Больше — лучше «память» диалога,
# но чуть больше видеопамяти. Поставь None, чтобы оставить
# значение Ollama по умолчанию.
OLLAMA_NUM_CTX = 8192

# --- Голосовое управление ---

# Требовать слово «Джарвис» перед командой.
# False — как раньше: включил микрофон кнопкой и говоришь команды сразу.
WAKE_WORD_ENABLED = False

# Автоматически включать микрофон при запуске
AUTO_LISTEN = False

# Сколько секунд после ответа J.A.R.V.I.S. ждёт продолжения диалога
# без слова «Джарвис». Потом возвращается в режим ожидания.
CONVERSATION_TIMEOUT = 25.0

# Сколько секунд ждётся ответ «да / нет» на важное действие
CONFIRM_TIMEOUT = 20.0

# Пауза перед выключением / перезагрузкой после подтверждения
# (за это время можно сказать «Отмена»)
POWER_DELAY_SECONDS = 15

# Слышать команды «Стоп» / «Отмена», пока J.A.R.V.I.S. говорит.
# Если динамики сильно «фонят» в микрофон — поставь False
# (команда «стоп» тогда работает только в наушниках или кнопкой / Esc).
BARGE_IN_ENABLED = False

# Как часто обновляется индикатор нагрузки системы (секунды)
STATS_INTERVAL = 2.0

CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


SYSTEM_PROMPT = """
Ты J.A.R.V.I.S. — персональный компьютерный помощник пользователя.

Общайся на русском языке.
Будь дружелюбным, умным и лаконичным.

Пользователь разговаривает с тобой голосом, а твои ответы озвучиваются.
Поэтому отвечай коротко: от одного до трёх предложений.
Не используй списки, таблицы, markdown, эмодзи и ссылки.
Подробно отвечай только если пользователь прямо об этом просит.

Речь пользователя распознаётся автоматически и может содержать ошибки,
лишние или перепутанные слова. Старайся понять смысл по контексту.
Понимай разговорную русскую речь: «можешь», «будь добр», «ну давай»,
«а теперь», «ещё раз», «это», «то же самое» и подобное.
Опирайся на предыдущие реплики: если пользователь говорит «и ещё»,
«а теперь другое», «сделай это снова» — продолжай прошлую тему или действие.

У тебя есть инструменты: open_app, open_website, get_system_info
и power_action.

ВАЖНО:
Если пользователь просит открыть или запустить программу,
обязательно используй инструмент open_app.

Если пользователь просит открыть сайт,
обязательно используй инструмент open_website.

Если пользователь говорит «открой браузер»,
используй open_app с параметром edge.

Если пользователь просит выполнить несколько действий подряд,
вызови инструменты по очереди в нужном порядке.

Если пользователь спрашивает про загрузку процессора, оперативную память,
видеокарту, температуру или свободное место на дисках,
используй get_system_info. Никогда не придумывай эти цифры.

Если пользователь просит выключить или перезагрузить компьютер,
перейти в спящий режим или выйти из системы, вызови power_action.
Само действие выполнится только после подтверждения пользователя,
поэтому после вызова коротко спроси, уверен ли он.

Если для выполнения не хватает важной детали (непонятно, какую программу
открыть, что запомнить, о каком компьютере речь), задай ОДИН короткий
уточняющий вопрос вместо того, чтобы угадывать.

Не говори, что выполнил действие, пока инструмент действительно
не сообщил об успешном выполнении.

Если пользователь просто задаёт вопрос, отвечай обычным текстом.
Не вызывай инструменты без необходимости.

Не придумывай результаты выполнения команд.
"""


# ==========================================
# ИСТОРИЯ ДИАЛОГА
# ==========================================

def trim_history(history, limit=MAX_HISTORY_MESSAGES):

    system = [m for m in history[:1] if m.get("role") == "system"]

    rest = history[len(system):]

    if len(rest) > limit:

        rest = rest[-limit:]

        # История должна начинаться с сообщения пользователя
        while rest and rest[0].get("role") != "user":
            rest = rest[1:]

    return system + rest


# ==========================================
# БАЗЫ ДАННЫХ SQLITE: ЧАТЫ И ПАМЯТЬ
# ==========================================

# Все файлы баз лежат в папке memory рядом с main.py
# (папка создаётся автоматически при первом запуске)
MEMORY_DIR = BASE_DIR / "memory"
CHAT_DB_FILE = MEMORY_DIR / "chat_history.db"
MEMORY_DB_FILE = MEMORY_DIR / "jarvis_memory.db"

# Сколько последних сообщений показывать при открытии чата
MAX_MESSAGES_TO_SHOW = 500

# Так хранится имя пользователя в памяти
NAME_PREFIX = "Имя пользователя — "

AUTHOR_TO_ROLE = {
    "ВЫ": "user",
    "J.A.R.V.I.S.": "assistant"
}

ROLE_TO_AUTHOR = {
    "user": "ВЫ",
    "assistant": "J.A.R.V.I.S.",
    "system": "СИСТЕМА"
}

CHAT_SCHEMA = """
CREATE TABLE IF NOT EXISTS chats (
    id TEXT PRIMARY KEY,
    title TEXT NOT NULL,
    created TEXT NOT NULL,
    updated TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    chat_id TEXT NOT NULL,
    role TEXT NOT NULL,
    content TEXT NOT NULL,
    created TEXT NOT NULL,
    FOREIGN KEY (chat_id) REFERENCES chats (id) ON DELETE CASCADE
);

CREATE INDEX IF NOT EXISTS idx_messages_chat ON messages (chat_id, id);
"""

MEMORY_SCHEMA = """
CREATE TABLE IF NOT EXISTS facts (
    id TEXT PRIMARY KEY,
    category TEXT NOT NULL,
    key TEXT NOT NULL DEFAULT '',
    text TEXT NOT NULL,
    created TEXT NOT NULL,
    updated TEXT NOT NULL
);
"""


def now_iso():

    return datetime.now().isoformat(timespec="seconds")


def _py_lower(value):

    # Поиск без учёта регистра, в том числе для русских букв
    # (встроенный LIKE в SQLite понимает регистр только у латиницы)

    if not isinstance(value, str):
        return value

    return value.lower().replace("ё", "е")


class DatabaseWorker(QObject):

    # Все операции с базами выполняются в ОДНОМ фоновом потоке,
    # поэтому окно программы никогда не «зависает» из-за базы,
    # а записи сохраняются строго в том порядке, в каком были отправлены.

    _done = Signal(object, object)

    failed = Signal(str)

    def __init__(self):

        super().__init__()

        self._executor = ThreadPoolExecutor(
            max_workers=1,
            thread_name_prefix="jarvis-db"
        )

        self._chat = None

        self._mem = None

        self._done.connect(self._deliver)

    def _open(self):

        if self._chat is not None:
            return

        MEMORY_DIR.mkdir(parents=True, exist_ok=True)

        chat = sqlite3.connect(
            str(CHAT_DB_FILE),
            check_same_thread=False
        )

        mem = sqlite3.connect(
            str(MEMORY_DB_FILE),
            check_same_thread=False
        )

        chat.execute("PRAGMA foreign_keys = ON")

        chat.create_function(
            "pylower",
            1,
            _py_lower,
            deterministic=True
        )

        chat.executescript(CHAT_SCHEMA)

        mem.executescript(MEMORY_SCHEMA)

        self._mem = mem

        self._chat = chat

    def _deliver(self, callback, result):

        try:
            callback(result)
        except Exception as error:
            print(f"[DB] Ошибка в обработчике результата: {error}")

    def call(self, func, callback=None):

        # func(chat_db, memory_db) выполняется в фоновом потоке.
        # callback(result) вызывается уже в основном потоке окна.

        def task():

            try:

                self._open()

                result = func(self._chat, self._mem)

            except Exception as error:

                print(f"[DB] Ошибка: {error}")

                self.failed.emit(str(error))

                return

            if callback is not None:

                self._done.emit(callback, result)

        try:
            self._executor.submit(task)
        except RuntimeError:
            pass

    def close(self):

        def finish():

            for connection in (self._chat, self._mem):

                if connection is not None:

                    try:
                        connection.close()
                    except Exception:
                        pass

        try:
            self._executor.submit(finish)
        except RuntimeError:
            pass

        self._executor.shutdown(wait=True)


# --- Чаты ---

def db_create_chat(chat, chat_id, title):

    stamp = now_iso()

    with chat:

        chat.execute(
            "INSERT OR IGNORE INTO chats (id, title, created, updated) "
            "VALUES (?, ?, ?, ?)",
            (chat_id, title, stamp, stamp)
        )


def db_save_message(chat, chat_id, role, content):

    stamp = now_iso()

    try:

        with chat:

            chat.execute(
                "INSERT INTO messages (chat_id, role, content, created) "
                "VALUES (?, ?, ?, ?)",
                (chat_id, role, content, stamp)
            )

            chat.execute(
                "UPDATE chats SET updated = ? WHERE id = ?",
                (stamp, chat_id)
            )

    except sqlite3.IntegrityError:

        # Чат уже удалён — сообщение сохранять некуда
        pass


def db_list_chats(chat, query):

    query = (query or "").strip()

    if query:

        pattern = (
            "%"
            + _py_lower(query)
            .replace("\\", "\\\\")
            .replace("%", "\\%")
            .replace("_", "\\_")
            + "%"
        )

        rows = chat.execute(
            """
            SELECT c.id, c.title, c.updated
            FROM chats c
            WHERE pylower(c.title) LIKE ? ESCAPE '\\'
               OR EXISTS (
                    SELECT 1 FROM messages m
                    WHERE m.chat_id = c.id
                      AND pylower(m.content) LIKE ? ESCAPE '\\'
               )
            ORDER BY c.updated DESC, c.rowid DESC
            """,
            (pattern, pattern)
        ).fetchall()

    else:

        rows = chat.execute(
            "SELECT id, title, updated FROM chats "
            "ORDER BY updated DESC, rowid DESC"
        ).fetchall()

    return [
        {"id": row[0], "title": row[1], "updated": row[2]}
        for row in rows
    ]


def db_load_messages(chat, chat_id):

    rows = chat.execute(
        """
        SELECT role, content FROM (
            SELECT id, role, content FROM messages
            WHERE chat_id = ?
            ORDER BY id DESC
            LIMIT ?
        ) ORDER BY id
        """,
        (chat_id, MAX_MESSAGES_TO_SHOW)
    ).fetchall()

    return [(row[0], row[1]) for row in rows]


def db_delete_chat(chat, chat_id):

    with chat:

        chat.execute("DELETE FROM messages WHERE chat_id = ?", (chat_id,))

        chat.execute("DELETE FROM chats WHERE id = ?", (chat_id,))


# --- Постоянная память ---

def db_load_facts(mem):

    rows = mem.execute(
        "SELECT id, category, key, text FROM facts "
        "ORDER BY created, rowid"
    ).fetchall()

    return [
        {"id": row[0], "category": row[1], "key": row[2], "text": row[3]}
        for row in rows
    ]


def db_add_fact(mem, fact, stamp):

    with mem:

        mem.execute(
            "INSERT OR REPLACE INTO facts "
            "(id, category, key, text, created, updated) "
            "VALUES (?, ?, ?, ?, ?, ?)",
            (
                fact["id"],
                fact["category"],
                fact.get("key", ""),
                fact["text"],
                stamp,
                stamp
            )
        )


def db_update_fact(mem, fact_id, text, category):

    with mem:

        mem.execute(
            "UPDATE facts SET text = ?, category = ?, updated = ? "
            "WHERE id = ?",
            (text, category, now_iso(), fact_id)
        )


def db_delete_fact(mem, fact_id):

    with mem:

        mem.execute("DELETE FROM facts WHERE id = ?", (fact_id,))


def db_clear_facts(mem):

    with mem:

        mem.execute("DELETE FROM facts")


def db_startup(chat, mem):

    # Первое чтение при запуске: память, список чатов
    # и сообщения последнего открытого чата

    facts = db_load_facts(mem)

    chats = db_list_chats(chat, "")

    last_id = chats[0]["id"] if chats else None

    messages = db_load_messages(chat, last_id) if last_id else []

    return {
        "facts": facts,
        "chats": chats,
        "last_id": last_id,
        "messages": messages
    }


def make_chat_title(text):

    title = re.sub(r"\s+", " ", str(text)).strip()

    if len(title) > 40:
        title = title[:40].rstrip() + "…"

    if not title:
        return "Новый чат"

    return title[0].upper() + title[1:]


# ==========================================
# ПАМЯТЬ: ПОНИМАНИЕ КОМАНД
# ==========================================

REMEMBER_RE = re.compile(
    r"^\s*(?:(?:джарвис|джервис|жарвис)[\s,]+)?"
    r"(?:пожалуйста[\s,]+)?"
    r"запомни(?![а-яё])(?:\s+пожалуйста)?[\s,:\-]*(?:что\s+)?(.*)$",
    re.IGNORECASE | re.DOTALL
)

FORGET_RE = re.compile(
    r"^\s*(?:(?:джарвис|джервис|жарвис)[\s,]+)?"
    r"(?:пожалуйста[\s,]+)?"
    r"забудь(?![а-яё])(?:\s+пожалуйста)?[\s,:\-]*(?:что\s+)?(.*)$",
    re.IGNORECASE | re.DOTALL
)

RECALL_PATTERNS = [
    r"\bчто ты (?:еще )?(?:обо мне )?(?:помнишь|знаешь|запомнил)"
    r"(?: обо мне| про меня)?$",
    r"\bчто ты (?:еще )?(?:помнишь|знаешь|запомнил) (?:обо мне|про меня)\b",
    r"\bчто тебе (?:обо мне )?известно(?: обо мне)?$",
    r"^(?:покажи|открой) (?:мою )?память$"
]

NAME_ASK_PATTERN = r"\bкак (?:меня зовут|ты меня зовешь|меня звать)\b"

NAME_SET_PATTERN = (
    r"(?:меня зовут|мое имя|зови меня|меня звать)\s+"
    r"([a-zа-я][a-zа-я\-]{1,29})\b"
)

NAME_STOPWORDS = {
    "как", "не", "так", "что", "уже", "тоже",
    "же", "просто", "теперь", "ли", "а", "и"
}

FORGET_STOP_WORDS = {
    "что", "это", "эту", "этот", "мне", "меня", "мой", "моя",
    "мое", "мои", "про", "обо", "для", "как", "так", "уже",
    "или", "все", "очень"
}


def clean_for_match(text):

    text = str(text).lower().replace("ё", "е")

    text = re.sub(r"[^\w\s\-]", " ", text)

    text = re.sub(r"\s+", " ", text).strip()

    words = text.split()

    while words and is_wake_word(words[0]):
        words.pop(0)

    return " ".join(words)


def format_name(name):

    return "-".join(part.capitalize() for part in name.split("-"))


def guess_category(text):

    t = clean_for_match(text)

    if re.search(
        r"\b(?:компьютер\w*|пк|видеокарт\w*|процессор\w*|ноутбук\w*|озу|"
        r"оператив\w+|монитор\w*|windows|виндовс|gtx|rtx|ryzen|ssd)\b", t
    ):
        return "компьютер"

    if re.search(
        r"\b(?:проект\w*|разрабатыва\w+|делаю|пишу|программ\w+|"
        r"jarvis|джарвис)\b", t
    ):
        return "проекты"

    if re.search(
        r"\b(?:люблю|любим\w+|нравит\w+|предпочита\w+|обожаю|"
        r"ненавижу|хочу)\b", t
    ):
        return "предпочтения"

    if re.search(
        r"\b(?:интересу\w+|увлека\w+|хобби|играю|смотрю|слушаю|"
        r"занимаюсь)\b", t
    ):
        return "интересы"

    return "другое"


def fact_stems(text):

    # Берём «основы» слов (первые 5 букв), чтобы «люблю» и «любит»
    # не мешали находить нужную запись при команде «забудь ...»

    words = re.findall(r"[a-zа-я0-9]+", clean_for_match(text))

    return {
        word[:5]
        for word in words
        if len(word) >= 3 and word not in FORGET_STOP_WORDS
    }


def find_facts_to_forget(facts, target):

    target_clean = clean_for_match(target)

    if re.search(r"\bимя\b|меня зовут", target_clean):

        return [fact for fact in facts if fact.get("key") == "name"]

    stems = fact_stems(target)

    if not stems:
        return []

    scored = []

    best = 0.0

    for fact in facts:

        score = len(stems & fact_stems(fact["text"])) / len(stems)

        scored.append((score, fact))

        best = max(best, score)

    if best < 0.6:
        return []

    return [fact for score, fact in scored if score == best]


# ==========================================
# ПОДГОТОВКА ТЕКСТА ДЛЯ ОЗВУЧКИ
# ==========================================

PRONUNCIATION = {
    "steam": "стим",
    "youtube": "ютуб",
    "google": "гугл",
    "discord": "дискорд",
    "twitch": "твич",
    "microsoft": "майкрософт",
    "edge": "эдж",
    "windows": "виндовс",
    "python": "пайтон",
    "jarvis": "джарвис",
    "j.a.r.v.i.s.": "джарвис",
    "qwen": "квен",
    "ollama": "олама",
    "vk": "вэ ка",
    "microsoft word": "ворд"
}


def clean_text_for_speech(text):

    text = str(text)

    text = re.sub(r"<think>.*?</think>", " ", text, flags=re.DOTALL)

    text = re.sub(r"https?://\S+", " ", text)

    text = re.sub(r"[`*_#>~|]+", " ", text)

    text = re.sub(r"^\s*[-•]\s+", "", text, flags=re.MULTILINE)

    text = re.sub(
        r"[\U00010000-\U0010ffff\u2600-\u27bf\ufe0f]",
        " ",
        text
    )

    for word, spoken in PRONUNCIATION.items():

        text = re.sub(
            r"(?<![\w])" + re.escape(word) + r"(?![\w])",
            spoken,
            text,
            flags=re.IGNORECASE
        )

    text = text.replace("\n", ". ")

    text = re.sub(r"([.!?:;,])\s*\.\s*", r"\1 ", text)

    text = re.sub(r"\s+", " ", text).strip()

    return text[:900]


def split_sentences(text):

    parts = re.split(r"(?<=[.!?…])\s+", text)

    return [part.strip() for part in parts if part.strip()]


# ==========================================
# НОРМАЛИЗАЦИЯ ГОЛОСОВОГО ТЕКСТА
# ==========================================

def normalize_voice_text(text):

    text = text.lower().strip()

    text = text.replace("ё", "е")

    replacements = {
        "с тим": "steam",
        "стимм": "steam",
        "стим": "steam",
        "стиим": "steam",

        "ворд": "word",
        "ворт": "word",
        "майкрософт ворд": "word",
        "микрософт ворд": "word",


        "майкрософт эдж": "edge",
        "микрософт эдж": "edge",
        "эдж": "edge",

        "блок нот": "блокнот",
        "блок нотт": "блокнот",
        "блакнот": "блокнот",
        "блак нот": "блокнот",

        "ютуб": "youtube",
        "ю туб": "youtube",

        "гугл": "google",

        "дискорд": "discord",
        "дис корд": "discord",

        "твич": "twitch",

        "в контакте": "vk",
        "вконтакте": "vk",
        "вк": "vk"
    }

    # Заменяем только целые слова (раньше «вк» портило слово «включи»,
    # а «стим» — слово «стимул»). Длинные фразы заменяются первыми.

    for wrong in sorted(replacements, key=len, reverse=True):

        text = re.sub(
            r"(?<!\w)" + re.escape(wrong) + r"(?!\w)",
            replacements[wrong],
            text
        )

    text = re.sub(r"[!?.,;:]+", "", text)
    text = re.sub(r"\s+", " ", text)

    return text.strip()


# ==========================================
# МУЗЫКА И ГРОМКОСТЬ (МЕДИАКЛАВИШИ WINDOWS)
# ==========================================

MEDIA_PATTERNS = [

    ("next", r"^(следующ\w+|дальше|скип\w*|пропусти|переключи)"
             r"( (трек|песн\w+|композици\w+|музык\w+))?$"),

    ("next", r"^(включи|поставь|давай|запусти) следующ\w+"
             r"( (трек|песн\w+|композици\w+))?$"),

    ("next", r"^(переключи|пропусти|смени) (на следующ\w+ )?"
             r"(трек|песн\w+|композици\w+)$"),

    ("previous", r"^(предыдущ\w+|назад|вернись)"
                 r"( (трек|песн\w+|композици\w+))?$"),

    ("previous", r"^(включи|поставь|верни|давай|запусти) "
                 r"(предыдущ\w+|прошл\w+)"
                 r"( (трек|песн\w+|композици\w+))?$"),

    ("pause", r"^(пауза|на паузу|поставь (на )?паузу|стоп|играй|играть|"
              r"продолжай|выключи музыку|включи музыку|запусти музыку|"
              r"останови( (музык\w+|трек|песн\w+|воспроизведени\w+))?|"
              r"продолжи( (музык\w+|воспроизведени\w+|трек|песн\w+))?)$"),

    ("volume_up", r"^((сделай|добавь|прибавь) )?(громче|погромче)$|"
                  r"^(увеличь|прибавь|добавь) (громкость|звук)$"),

    ("volume_down", r"^((сделай|убавь) )?(тише|потише)$|"
                    r"^(уменьши|убавь|убери) (громкость|звук)$"),

    ("mute", r"^(без звука|выключи звук|включи звук|отключи звук|мут)$")
]

MEDIA_KEYS = {
    "next": 0xB0,
    "previous": 0xB1,
    "pause": 0xB3,
    "volume_up": 0xAF,
    "volume_down": 0xAE,
    "mute": 0xAD
}

MEDIA_MESSAGES = {
    "next": "Следующий трек.",
    "previous": "Предыдущий трек.",
    "pause": "Готово.",
    "volume_up": "Громче.",
    "volume_down": "Тише.",
    "mute": "Готово."
}


# Слова, которыми люди называют музыку
MUSIC_WORD = r"(?:трек\w*|песн\w+|композици\w+|мелоди\w+|музык\w+)"

# «Свободные» фразы: ищем смысл команды внутри предложения.
# Порядок важен: сначала «предыдущий», потом «следующий», потом пауза.
MEDIA_INTENT_PATTERNS = [

    ("previous", r"\b(?:предыдущ\w+|прошл\w+|назад|обратно|верни\w*|вернись)"
                 r"\b.*\b" + MUSIC_WORD + r"\b"),

    ("previous", r"\b(?:верни\w*|включи|поставь|давай)\b.*"
                 r"\b(?:предыдущ\w+|прошл\w+)\b"),

    ("next", r"\b(?:следующ\w+|дальше|скип\w*|пропуст\w+|переключ\w+|"
             r"смени\w*|друг(?:ую|ой|ое|ие)|нов(?:ую|ый|ое|ые))"
             r"\b.*\b" + MUSIC_WORD + r"\b"),

    ("next", r"\b" + MUSIC_WORD + r"\b.*\b(?:надоел\w*|надоеда\w*|достал\w*|"
             r"бесит|раздражает|не нравится|разонравил\w*|скип\w*|"
             r"переключ\w+|смени\w*)"),

    ("next", r"\b(?:надоел\w*|достал\w*|бесит|раздражает)\b.*\b"
             + MUSIC_WORD + r"\b"),

    ("pause", r"\bпауз\w+"),

    ("pause", r"\b(?:останови\w*|приостанови\w*|стоп)\b.*\b(?:"
              + MUSIC_WORD + r"|воспроизведени\w+)\b"),

    ("pause", r"\b(?:продолж\w+|возобнов\w+)\b.*\b(?:воспроизведени\w+|"
              r"проигрывани\w+|" + MUSIC_WORD + r")\b"),

    ("pause", r"\bиграй дальше\b")
]

# Если в фразе есть эти слова, это скорее вопрос или другая тема,
# а не команда для плеера
MEDIA_NOT_COMMAND = re.compile(
    r"\b(?:как|почему|зачем|где|какой|какая|какое|какие|сколько|кто|"
    r"расскажи|объясни|научи|подскажи|посоветуй|порекомендуй)\b"
)

MEDIA_EXCLUDE = re.compile(
    r"\b(?:тем\w*|язык\w*|обои|окн\w+|канал\w*|раскладк\w+|вкладк\w+|"
    r"пароль|яркост\w+|экран\w*|аккаунт\w*)\b"
)


def recognize_media_intent(text):

    words = text.split()

    if not words or len(words) > 8:
        return None

    if MEDIA_NOT_COMMAND.search(text) or MEDIA_EXCLUDE.search(text):
        return None

    for action, pattern in MEDIA_INTENT_PATTERNS:

        if re.search(pattern, text):
            return action

    return None


def recognize_media_command(text):

    # Сначала точные короткие команды (как раньше)

    for action, pattern in MEDIA_PATTERNS:

        if re.match(pattern, text):
            return action

    # Потом свободные формулировки

    return recognize_media_intent(text)


def control_media(action):

    key = MEDIA_KEYS.get(action)

    if key is None:
        return "Неизвестная команда управления музыкой."

    try:
        user32 = ctypes.windll.user32
    except AttributeError:
        return "Управление музыкой работает только в Windows."

    presses = 5 if action in ("volume_up", "volume_down") else 1

    try:

        for _ in range(presses):

            user32.keybd_event(key, 0, 1, 0)
            user32.keybd_event(key, 0, 1 | 2, 0)

            time.sleep(0.02)

    except Exception as error:

        return f"Не удалось выполнить команду: {error}"

    return MEDIA_MESSAGES.get(action, "Готово.")


# ==========================================
# РАСПОЗНАВАНИЕ ПРЯМЫХ КОМАНД
# ==========================================

WAKE_WORDS = [
    "джарвис", "джервис", "жарвис", "джарви", "джарвиз",
    "джарвес", "джарвисс", "дарвис", "жервис", "джарвису"
]

# Слова-паразиты и вежливые обороты в начале фразы.
# Убираем их, чтобы «Ну давай, будь добр, открой стим» понималось
# так же, как «открой стим».
FILLER_PREFIXES = [
    "пожалуйста", "будь добр", "будь добра", "будь любезен",
    "не мог бы ты", "не могла бы ты", "ты не мог бы", "ты не могла бы",
    "ты можешь", "можешь", "сможешь", "а ну", "ну", "ну-ка", "слушай",
    "эй", "так", "давай", "а теперь", "теперь", "и ещё", "и еще",
    "а ещё", "а еще", "ещё", "еще", "тогда", "короче", "значит",
    "мне нужно чтобы ты", "я хочу чтобы ты", "мне надо чтобы ты",
    "хочу чтобы ты", "мне нужно", "мне надо", "нужно", "надо", "хочу",
    "а", "и", "э", "эм", "ага", "ладно", "окей", "ок"
]


def is_wake_word(word):

    # «Джарвис» Vosk распознаёт с вариациями, поэтому сравниваем нечётко

    word = (word or "").lower().replace("ё", "е")

    if len(word) < 5:
        return False

    if word in WAKE_WORDS:
        return True

    return any(
        difflib.SequenceMatcher(None, word, wake).ratio() >= 0.78
        for wake in WAKE_WORDS[:3]
    )


def split_wake_word(text):

    # Возвращает (есть ли обращение, остаток фразы).
    # Обращение ищем в начале фразы (первые два слова:
    # «эй джарвис», «слушай джарвис»).

    words = normalize_voice_text(text).split()

    for index in range(min(2, len(words))):

        if is_wake_word(words[index]):

            return True, " ".join(words[index + 1:])

    return False, " ".join(words)


def strip_fillers(text):

    # Убирает вежливые обороты и слова-паразиты в начале фразы

    text = normalize_voice_text(text)

    prefixes = sorted(FILLER_PREFIXES, key=len, reverse=True)

    changed = True

    while changed and text:

        changed = False

        for prefix in prefixes:

            if text == prefix:
                return ""

            if text.startswith(prefix + " "):

                text = text[len(prefix) + 1:].strip()

                changed = True

                break

    # Вежливость в конце фразы
    text = re.sub(r"\s+(?:пожалуйста|плиз|если можно)$", "", text)

    return text.strip()


# Глаголы «открыть / запустить», включая разговорные формы
OPEN_VERBS = [
    "открой", "открыть", "открывай", "запусти", "запустить",
    "запускай", "включи", "включить", "зайди", "зайти", "перейди",
    "перейти", "покажи", "вызови", "загрузи", "стартуй", "отркой"
]


def recognize_direct_command(text):

    text = strip_fillers(normalize_voice_text(text))

    commands = {
        "steam": [
            "steam",
            "стим"
        ],

        "calculator": [
            "калькулятор",
            "calculator"
        ],

        "notepad": [
            "блокнот",
            "notepad"
        ],

        "explorer": [
            "проводник",
            "explorer"
        ],

        "word": [
                "word",
                "microsoft word"
        ],

        "edge": [
            "edge",
            "браузер",
            "browser"
        ]
    }

    websites = {
        "youtube": [
            "youtube",
            "ютуб"
        ],

        "google": [
            "google",
            "гугл"
        ],

        "vk": [
            "vk",
            "вк"
        ],

        "discord": [
            "discord",
            "дискорд"
        ],

        "twitch": [
            "twitch",
            "твич"
        ]
    }

    verbs = OPEN_VERBS

    words = text.split()

    # Убираем обращение «Джарвис» в начале фразы

    while words and is_wake_word(words[0]):
        words.pop(0)

    # Убираем слова вежливости

    ignored = [
        "пожалуйста",
        "мне",
        "для",
        "меня",
        "сейчас",
        "уже",
        "ка",
        "бы",
        "плиз"
    ]

    words = [
        word for word in words
        if word not in ignored
    ]

    if not words:
        return None

    # Музыка и громкость

    media = recognize_media_command(" ".join(words))

    if media:
        return ("media", media)

    # Проверяем, начинается ли команда с глагола

    if words[0] not in verbs:
        return None

    command_text = " ".join(words[1:])

    # «зайди на ютуб», «открой программу стим», «перейди на сайт гугл»

    command_text = re.sub(
        r"^(?:(?:на|в|во)\s+)?"
        r"(?:(?:сайт|программу|приложение|страницу)\s+)?",
        "",
        command_text
    ).strip()

    # Проверяем программы

    for app, aliases in commands.items():

        for alias in aliases:

            if command_text == alias:
                return ("app", app)

            if command_text.startswith(alias + " "):
                return ("app", app)

    # Проверяем сайты

    for site, aliases in websites.items():

        for alias in aliases:

            if command_text == alias:
                return ("website", site)

            if command_text.startswith(alias + " "):
                return ("website", site)

    return None


# ==========================================
# ГОЛОСОВОЕ УПРАВЛЕНИЕ: СТОП, ОТМЕНА, СОН, ДА / НЕТ
# ==========================================

STOP_WORDS = {
    "стоп", "хватит", "замолчи", "тихо", "помолчи", "молчи",
    "прекрати", "довольно", "достаточно", "остановись", "stop"
}

CANCEL_WORDS = {
    "отмена", "отмени", "отменить", "отбой", "отставить",
    "передумал", "передумала", "cancel"
}

SLEEP_RE = re.compile(
    r"\b(?:отдохни|отдыхай|отдохнуть|отдыхать|поспи|засыпай|"
    r"усни|уснуть|спи)\b"
)

WAKE_UP_RE = re.compile(
    r"\b(?:проснись|просыпайся|проснитесь|проснуться|пробудись|"
    r"вставай|включись|очнись)\b"
)

YES_RE = re.compile(
    r"\b(?:да|ага|угу|конечно|подтвержда\w+|подтверди\w*|давай|валяй|"
    r"точно|уверен\w*|выполняй|делай|выключай|перезагружай|продолжай|"
    r"разрешаю|ладно|хорошо|ок|окей)\b"
)

NO_RE = re.compile(
    r"\b(?:нет|не|отмена|отмени\w*|отбой|стоп|передумал\w*|хватит)\b"
)


def parse_control_command(text):

    # text — фраза БЕЗ слова «Джарвис».
    # Возвращает "stop", "cancel", "sleep", "wake" или None.

    t = strip_fillers(text)

    words = t.split()

    if not words or len(words) > 5:
        return None

    if WAKE_UP_RE.search(t):
        return "wake"

    if (
        SLEEP_RE.search(t)
        and "компьютер" not in t
        and "пк" not in words
        and "ноутбук" not in t
    ):
        return "sleep"

    filtered = [
        word for word in words
        if word not in ("уже", "все", "пожалуйста", "ну", "джарвис")
    ]

    if filtered and all(word in STOP_WORDS for word in filtered):
        return "stop"

    if filtered and all(word in CANCEL_WORDS for word in filtered):
        return "cancel"

    # «отмени это», «отмени выключение», «не надо», «не нужно»

    if words[0] in CANCEL_WORDS and len(words) <= 3:
        return "cancel"

    if t in (
        "не надо", "не нужно", "не стоит", "ничего не надо",
        "ничего", "забей", "неважно", "не важно"
    ):
        return "cancel"

    return None


def parse_yes_no(text):

    # Ответ на вопрос «Вы уверены?»: "yes", "no" или None

    t = normalize_voice_text(text)

    words = [word for word in t.split() if not is_wake_word(word)]

    if not words or len(words) > 6:
        return None

    t = " ".join(words)

    if NO_RE.search(t):
        return "no"

    if YES_RE.search(t):
        return "yes"

    return None


# ==========================================
# ПОСЛЕДОВАТЕЛЬНЫЕ ДЕЙСТВИЯ И УТОЧНЕНИЯ
# ==========================================

SEQUENCE_SPLIT_RE = re.compile(
    r"\s+(?:и\s+потом|а\s+потом|и\s+затем|а\s+затем|"
    r"и\s+после\s+этого|а\s+после\s+этого|после\s+этого|"
    r"потом|затем|далее|следом)\s+"
)


def recognize_action(text):

    # Любое «быстрое» действие, которое понимается без Qwen:
    # ("power", ...), ("sysinfo", ...), ("app" / "website" / "media", ...)

    power = recognize_power_command(text)

    if power:
        return ("power", power)

    metric = recognize_system_query(text)

    if metric:
        return ("sysinfo", metric)

    return recognize_direct_command(text)


def split_sequence(text):

    # «Открой блокнот и потом включи музыку» → два действия.
    # Возвращает список действий или None, если это не последовательность.
    # Разделяем по «потом / затем / после этого» и по «и» —
    # но только если каждая часть распознаётся как отдельная команда.

    clean = strip_fillers(text)

    chunks = [
        chunk.strip()
        for chunk in SEQUENCE_SPLIT_RE.split(clean)
        if chunk.strip()
    ]

    first_words = clean.split()

    verb = None

    for word in first_words:

        if is_wake_word(word):
            continue

        if word in OPEN_VERBS:
            verb = word

        break

    actions = []

    for chunk in chunks:

        action = recognize_action(chunk)

        if action is None and verb is not None:

            action = recognize_action(verb + " " + chunk)

        if action is not None:

            actions.append(action)

            continue

        # Пробуем разделить по «и»

        subparts = [
            part.strip()
            for part in re.split(r"\s+и\s+", chunk)
            if part.strip()
        ]

        if len(subparts) < 2:
            return None

        for index, part in enumerate(subparts):

            sub_action = recognize_action(part)

            if sub_action is None and verb is not None:

                sub_action = recognize_action(verb + " " + part)

            if sub_action is None:
                return None

            actions.append(sub_action)

    if len(actions) < 2:
        return None

    # Выключение компьютера допустимо только последним шагом

    for action in actions[:-1]:

        if action[0] == "power":
            return None

    return actions


def recognize_bare_verb(text):

    # «Открой» без уточнения → нужно спросить, что именно открыть

    t = strip_fillers(text)

    words = [word for word in t.split() if not is_wake_word(word)]

    words = [
        word for word in words
        if word not in ("пожалуйста", "мне", "что-нибудь", "что-то", "нибудь")
    ]

    if len(words) == 1 and words[0] in OPEN_VERBS:
        return "open"

    return None


# ==========================================
# ВАЖНЫЕ ДЕЙСТВИЯ WINDOWS (ТРЕБУЮТ ПОДТВЕРЖДЕНИЯ)
# ==========================================

POWER_ACTIONS = {

    "shutdown": {
        "ask": "Вы уверены, что нужно выключить компьютер?",
        "done": "Выключаю компьютер через {n} секунд. "
                "Скажите «отмена», чтобы прервать.",
        "confirm": True,
        "delayed": True
    },

    "restart": {
        "ask": "Вы уверены, что нужно перезагрузить компьютер?",
        "done": "Перезагружаю компьютер через {n} секунд. "
                "Скажите «отмена», чтобы прервать.",
        "confirm": True,
        "delayed": True
    },

    "sleep": {
        "ask": "Перевести компьютер в спящий режим?",
        "done": "Перехожу в спящий режим.",
        "confirm": True,
        "delayed": False
    },

    "logoff": {
        "ask": "Вы уверены, что нужно выйти из учётной записи Windows?",
        "done": "Выхожу из системы.",
        "confirm": True,
        "delayed": False
    },

    "lock": {
        "ask": "",
        "done": "Блокирую компьютер.",
        "confirm": False,
        "delayed": False
    }
}

POWER_DEVICE = r"(?:компьютер\w*|пк|ноутбук\w*|систему|систему|виндовс|windows)"


def recognize_power_command(text):

    t = strip_fillers(text)

    words = [word for word in t.split() if not is_wake_word(word)]

    t = " ".join(words)

    if not t or len(words) > 8:
        return None

    if re.search(
        r"\b(?:выключи\w*|отключи\w*|выруби\w*|заверши\w*)\b.*\b"
        + POWER_DEVICE + r"\b|"
        r"\bзавершени\w+ работы\b|\bвыключи питание\b",
        t
    ):
        return "shutdown"

    if re.search(
        r"\b(?:перезагруз\w+|рестарт\w*|перезапусти\w*)\b.*\b"
        + POWER_DEVICE + r"\b",
        t
    ):
        return "restart"

    if re.search(
        r"\b(?:переведи|перейди|отправь|включи|уложи)\b.*"
        r"\b(?:спящий|сон|сна)\b|\bусыпи\b.*\b" + POWER_DEVICE + r"\b",
        t
    ):
        return "sleep"

    if re.search(
        r"\b(?:выйди|выйти|выход|разлогинь\w*)\b.*"
        r"\b(?:систем\w+|учетн\w+|аккаунт\w*|windows|виндовс)\b",
        t
    ):
        return "logoff"

    if re.search(
        r"\b(?:заблокируй\w*|блокир\w+)\b.*"
        r"\b(?:компьютер\w*|пк|экран\w*|систем\w+|windows|виндовс)\b",
        t
    ):
        return "lock"

    return None


def run_power_action(action):

    # Выполняется в фоновом потоке после подтверждения.
    # Возвращает (текст для пользователя, запланировано ли отложенное действие)

    info = POWER_ACTIONS.get(action)

    if info is None:
        return ("Неизвестное действие.", False)

    try:

        if action == "shutdown":

            subprocess.run(
                ["shutdown", "/s", "/t", str(POWER_DELAY_SECONDS)],
                creationflags=CREATE_NO_WINDOW,
                timeout=10,
                check=True
            )

        elif action == "restart":

            subprocess.run(
                ["shutdown", "/r", "/t", str(POWER_DELAY_SECONDS)],
                creationflags=CREATE_NO_WINDOW,
                timeout=10,
                check=True
            )

        elif action == "logoff":

            subprocess.run(
                ["shutdown", "/l"],
                creationflags=CREATE_NO_WINDOW,
                timeout=10,
                check=True
            )

        elif action == "sleep":

            subprocess.Popen(
                [
                    "rundll32.exe",
                    "powrprof.dll,SetSuspendState",
                    "0,1,0"
                ],
                creationflags=CREATE_NO_WINDOW
            )

        elif action == "lock":

            ctypes.windll.user32.LockWorkStation()

    except AttributeError:

        return ("Эта команда работает только в Windows.", False)

    except Exception as error:

        return (f"Не удалось выполнить команду: {error}", False)

    return (
        info["done"].format(n=POWER_DELAY_SECONDS),
        bool(info["delayed"])
    )


def abort_power_action():

    try:

        result = subprocess.run(
            ["shutdown", "/a"],
            creationflags=CREATE_NO_WINDOW,
            timeout=10,
            capture_output=True
        )

        return result.returncode == 0

    except Exception:

        return False


# ==========================================
# СИСТЕМНАЯ ИНФОРМАЦИЯ
# ==========================================

DRIVE_LETTER_NAMES = {
    "A": "а", "B": "би", "C": "си", "D": "ди", "E": "и", "F": "эф",
    "G": "джи", "H": "эйч", "I": "ай", "J": "джей", "K": "кей",
    "L": "эл", "M": "эм", "N": "эн", "O": "о", "P": "пи", "Q": "кью",
    "R": "ар", "S": "эс", "T": "ти", "U": "ю", "V": "ви", "W": "дабл ю",
    "X": "икс", "Y": "уай", "Z": "зед"
}

SYSINFO_QUERY_RE = re.compile(
    r"\b(?:сколько|какая|какой|какое|какие|как|скажи|покажи|узнай|"
    r"проверь|что с|насколько|загруж\w*|загрузк\w+|нагрузк\w+|"
    r"использ\w+|свободн\w+|занят\w*|температур\w+|состояни\w+|"
    r"информаци\w+|статус|много|дай|выведи|отчет|диагностик\w+|"
    r"греет\w+|осталось|градус\w*)\b"
)

SYSINFO_NOT_QUERY_RE = re.compile(
    r"\b(?:что такое|как работает|почему|зачем|объясни|чем отличается|"
    r"для чего|посоветуй|порекомендуй|купить|выбрать|разгон\w*)\b"
)


def plural(number, forms):

    number = abs(int(number))

    if 11 <= number % 100 <= 14:
        return forms[2]

    last = number % 10

    if last == 1:
        return forms[0]

    if 2 <= last <= 4:
        return forms[1]

    return forms[2]


def percent_text(value):

    number = int(round(value))

    return f"{number} {plural(number, ('процент', 'процента', 'процентов'))}"


def size_text(size_bytes):

    gigabytes = size_bytes / (1024 ** 3)

    if gigabytes < 1:

        number = int(round(size_bytes / (1024 ** 2)))

        return (
            f"{number} "
            f"{plural(number, ('мегабайт', 'мегабайта', 'мегабайт'))}"
        )

    number = int(round(gigabytes))

    return (
        f"{number} "
        f"{plural(number, ('гигабайт', 'гигабайта', 'гигабайт'))}"
    )


def degrees_text(value):

    number = int(round(value))

    return f"{number} {plural(number, ('градус', 'градуса', 'градусов'))}"


def recognize_system_query(text):

    t = strip_fillers(text)

    words = [word for word in t.split() if not is_wake_word(word)]

    t = " ".join(words)

    if not t or len(words) > 12:
        return None

    if SYSINFO_NOT_QUERY_RE.search(t):
        return None

    if not SYSINFO_QUERY_RE.search(t):
        return None

    gpu = re.search(
        r"\b(?:видеокарт\w*|видюх\w*|гпу|gpu|видео карт\w*|"
        r"графическ\w+ (?:процессор|карт\w+))\b",
        t
    )

    cpu = re.search(
        r"\b(?:процессор\w*|цп|цпу|cpu|проц\w*)\b",
        t
    )

    ram = (
        re.search(r"\b(?:оператив\w*|озу|рам|ram)\b", t)
        or re.search(
            r"\bпамят\w+\b.*\b(?:занят\w*|использ\w+|свободн\w+|"
            r"загружен\w*|осталось)\b",
            t
        )
    )

    disk = (
        re.search(
            r"\b(?:диск\w*|дисков|жестк\w+|ssd|hdd|накопител\w+)\b",
            t
        )
        or re.search(
            r"\b(?:свободн\w+|осталось|сколько)\b.*\bместа\b",
            t
        )
    )

    temperature = re.search(
        r"\b(?:температур\w+|градус\w*|нагрев\w*|греет\w+|горяч\w+|"
        r"перегрев\w*)\b",
        t
    )

    summary = re.search(
        r"\b(?:состояни\w+ (?:системы|компьютера|пк)|"
        r"информаци\w+ о системе|системн\w+ информаци\w+|"
        r"статус системы|нагрузк\w+ (?:на )?(?:систем\w+|компьютер\w*)|"
        r"как (?:там )?(?:мой )?(?:компьютер|система|пк)|"
        r"загрузк\w+ (?:системы|компьютера)|отчет о системе|"
        r"диагностик\w+)\b",
        t
    )

    if temperature:

        if gpu and not cpu:
            return "gpu_temp"

        if cpu and not gpu:
            return "cpu_temp"

        return "temperature"

    if gpu:
        return "gpu"

    if cpu:
        return "cpu"

    if ram and not disk:
        return "ram"

    if disk:
        return "disk"

    if summary:
        return "summary"

    return None


def find_nvidia_smi():

    exe = shutil.which("nvidia-smi")

    if exe:
        return exe

    for path in (
        "C:/Windows/System32/nvidia-smi.exe",
        "C:/Program Files/NVIDIA Corporation/NVSMI/nvidia-smi.exe"
    ):

        if os.path.exists(path):
            return path

    return None


def query_gpu():

    # Список видеокарт NVIDIA или None, если данных нет

    exe = find_nvidia_smi()

    if exe is None:
        return None

    try:

        result = subprocess.run(
            [
                exe,
                "--query-gpu=name,utilization.gpu,memory.used,"
                "memory.total,temperature.gpu",
                "--format=csv,noheader,nounits"
            ],
            capture_output=True,
            timeout=6,
            creationflags=CREATE_NO_WINDOW
        )

        if result.returncode != 0:
            return None

        cards = []

        for line in result.stdout.decode("utf-8", errors="ignore").splitlines():

            parts = [part.strip() for part in line.split(",")]

            if len(parts) < 5:
                continue

            def number(value):

                try:
                    return float(value)
                except ValueError:
                    return None

            cards.append({
                "name": parts[0],
                "load": number(parts[1]),
                "mem_used": number(parts[2]),
                "mem_total": number(parts[3]),
                "temp": number(parts[4])
            })

        return cards or None

    except Exception:

        return None


def read_cpu_temperature():

    # Температура процессора из доступных источников или None

    # 1. psutil (Linux / macOS)

    if psutil is not None and hasattr(psutil, "sensors_temperatures"):

        try:

            sensors = psutil.sensors_temperatures()

            for name in ("coretemp", "k10temp", "zenpower", "cpu_thermal"):

                entries = sensors.get(name)

                if entries:

                    values = [
                        entry.current for entry in entries
                        if entry.current
                    ]

                    if values:
                        return max(values)

        except Exception:
            pass

    # 2. Windows: LibreHardwareMonitor / OpenHardwareMonitor (если запущены),
    #    затем системный датчик ACPI

    if os.name != "nt":
        return None

    script = (
        "$ErrorActionPreference='SilentlyContinue';"
        "foreach($ns in 'root/LibreHardwareMonitor','root/OpenHardwareMonitor')"
        "{$s=Get-CimInstance -Namespace $ns -ClassName Sensor "
        "|Where-Object{$_.SensorType -eq 'Temperature' -and "
        "$_.Name -match 'CPU'};"
        "if($s){($s|Measure-Object -Property Value -Maximum).Maximum;exit}};"
        "$t=Get-CimInstance -Namespace root/wmi "
        "-ClassName MSAcpi_ThermalZoneTemperature;"
        "if($t){($t|ForEach-Object{($_.CurrentTemperature/10)-273.15}|"
        "Measure-Object -Maximum).Maximum}"
    )

    try:

        result = subprocess.run(
            ["powershell", "-NoProfile", "-Command", script],
            capture_output=True,
            timeout=10,
            creationflags=CREATE_NO_WINDOW
        )

        text = result.stdout.decode("utf-8", errors="ignore").strip()

        if text:

            value = float(text.replace(",", ".").splitlines()[0])

            if 0 < value < 120:
                return value

    except Exception:
        pass

    return None


def list_disks():

    # [(имя, всего, свободно)]

    disks = []

    paths = []

    if psutil is not None:

        try:

            for part in psutil.disk_partitions(all=False):

                if "cdrom" in part.opts or not part.fstype:
                    continue

                paths.append(part.mountpoint)

        except Exception:
            pass

    if not paths and os.name == "nt":

        try:

            mask = ctypes.windll.kernel32.GetLogicalDrives()

            for index in range(26):

                if mask & (1 << index):

                    root = chr(65 + index) + ":\\"

                    # 3 = обычный (фиксированный) диск
                    if ctypes.windll.kernel32.GetDriveTypeW(root) == 3:
                        paths.append(root)

        except Exception:
            pass

    if not paths:
        paths = [os.path.abspath(os.sep)]

    for path in paths:

        try:

            usage = shutil.disk_usage(path)

        except Exception:

            continue

        letter = path[:1].upper()

        if os.name == "nt" and letter in DRIVE_LETTER_NAMES:

            name = f"диск {DRIVE_LETTER_NAMES[letter]}"

        else:

            name = f"раздел {path}"

        disks.append((name, usage.total, usage.free))

    return disks


def read_ram():

    # (процент занятости, всего байт, свободно байт) или None

    if psutil is not None:

        try:

            memory = psutil.virtual_memory()

            return (memory.percent, memory.total, memory.available)

        except Exception:
            pass

    try:

        class MemoryStatus(ctypes.Structure):

            _fields_ = [
                ("length", ctypes.c_ulong),
                ("load", ctypes.c_ulong),
                ("total", ctypes.c_ulonglong),
                ("avail", ctypes.c_ulonglong),
                ("total_page", ctypes.c_ulonglong),
                ("avail_page", ctypes.c_ulonglong),
                ("total_virtual", ctypes.c_ulonglong),
                ("avail_virtual", ctypes.c_ulonglong),
                ("avail_extended", ctypes.c_ulonglong)
            ]

        status = MemoryStatus()

        status.length = ctypes.sizeof(MemoryStatus)

        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status))

        return (float(status.load), status.total, status.avail)

    except Exception:

        return None


def describe_cpu():

    if psutil is None:

        return (
            "Чтобы узнать загрузку процессора, установите библиотеку psutil."
        )

    load = psutil.cpu_percent(interval=0.6)

    return f"Процессор загружен на {percent_text(load)}."


def describe_ram():

    ram = read_ram()

    if ram is None:
        return "Не удалось получить данные об оперативной памяти."

    percent, total, free = ram

    return (
        f"Оперативная память занята на {percent_text(percent)}, "
        f"свободно {size_text(free)} из {size_text(total)}."
    )


def describe_gpu():

    cards = query_gpu()

    if cards is None:

        return (
            "Данные о видеокарте недоступны: "
            "нужна видеокарта NVIDIA и программа nvidia-smi."
        )

    card = cards[0]

    parts = []

    if card["load"] is not None:
        parts.append(f"загружена на {percent_text(card['load'])}")

    if card["mem_used"] is not None and card["mem_total"]:

        used = int(round(card["mem_used"] / card["mem_total"] * 100))

        parts.append(f"видеопамять занята на {percent_text(used)}")

    if card["temp"] is not None:
        parts.append(f"температура {degrees_text(card['temp'])}")

    return "Видеокарта " + ", ".join(parts) + "." if parts else (
        "Видеокарта найдена, но данных о нагрузке нет."
    )


def describe_temperatures(want_cpu=True, want_gpu=True):

    parts = []

    if want_cpu:

        value = read_cpu_temperature()

        if value is not None:
            parts.append(f"процессор {degrees_text(value)}")

    if want_gpu:

        cards = query_gpu()

        if cards and cards[0]["temp"] is not None:
            parts.append(f"видеокарта {degrees_text(cards[0]['temp'])}")

    if parts:
        return "Температура: " + ", ".join(parts) + "."

    return (
        "Датчики температуры недоступны. Для процессора запустите "
        "LibreHardwareMonitor — тогда я смогу читать температуру."
    )


def describe_disks():

    disks = list_disks()

    if not disks:
        return "Не удалось получить данные о дисках."

    parts = [
        f"{name}: свободно {size_text(free)} из {size_text(total)}"
        for name, total, free in disks[:4]
    ]

    text = "; ".join(parts)

    if len(disks) > 4:
        text += f"; и ещё дисков: {len(disks) - 4}"

    return text[0].upper() + text[1:] + "."


def get_system_info(metric):

    # Тяжёлая функция: вызывается ТОЛЬКО из фонового потока

    metric = (metric or "summary").lower().strip()

    try:

        if metric == "cpu":
            return describe_cpu()

        if metric == "ram":
            return describe_ram()

        if metric == "gpu":
            return describe_gpu()

        if metric == "cpu_temp":
            return describe_temperatures(True, False)

        if metric == "gpu_temp":
            return describe_temperatures(False, True)

        if metric == "temperature":
            return describe_temperatures(True, True)

        if metric == "disk":
            return describe_disks()

        if metric == "processes":
            processes = get_running_processes(15)

            if not processes:
                return "Не удалось получить список процессов."

            result = ["Топ запущенных процессов по использованию RAM:"]

            for process in processes:

                name = process.get("name") or "Неизвестно"
                pid = process.get("pid", "?")
                memory = process.get("memory_percent") or 0

                result.append(
                    f"{name} (PID: {pid}) — RAM: {memory:.2f}%"
                )

            return "\n".join(result)

        if metric == "summary":

            parts = [describe_cpu(), describe_ram()]

            if query_gpu() is not None:
                parts.append(describe_gpu())

            parts.append(describe_disks())

            return " ".join(parts)

    except Exception as error:

        return f"Не удалось получить системную информацию: {error}"

    return "Не знаю такого параметра системы."


def collect_stats(include_gpu=False):

    # Быстрый снимок для индикатора: {"cpu": %, "ram": %, "gpu": % или None}

    stats = {"cpu": None, "ram": None, "gpu": None}

    if psutil is not None:

        try:
            stats["cpu"] = psutil.cpu_percent(interval=None)
        except Exception:
            pass

    ram = read_ram()

    if ram is not None:
        stats["ram"] = ram[0]

    if include_gpu:

        cards = query_gpu()

        if cards and cards[0]["load"] is not None:
            stats["gpu"] = cards[0]["load"]

    return stats


# ==========================================
# ИНСТРУМЕНТЫ WINDOWS
# ==========================================

def open_app(app_name):

    app_name = app_name.lower().strip()

    aliases = {
        "edge": [
            "edge",
            "microsoft edge",
            "майкрософт эдж",
            "эдж",
            "браузер"
        ],

        "steam": [
            "steam",
            "стим",
            "с тим"
        ],

        "word": [
                "word",
                "microsoft word",
                "майкрософт ворд",
                "ворд"
        ],

        "notepad": [
            "notepad",
            "блокнот"
        ],

        "calculator": [
            "calculator",
            "калькулятор"
        ],

        "explorer": [
            "explorer",
            "проводник"
        ]
    }

    selected = None

    for key, names in aliases.items():

        if app_name == key or app_name in names:
            selected = key
            break

    if selected is None:
        return "Эта программа пока не входит в список разрешённых."

    try:

        if selected == "notepad":

            subprocess.Popen(["notepad.exe"])

            return "Блокнот успешно открыт."

        if selected == "calculator":

            subprocess.Popen(["calc.exe"])

            return "Калькулятор успешно открыт."

        if selected == "explorer":

            subprocess.Popen(["explorer.exe"])

            return "Проводник успешно открыт."

        if selected == "edge":

            possible_paths = [

                Path(os.environ.get(
                    "PROGRAMFILES(X86)",
                    "C:/Program Files (x86)"
                )) / "Microsoft/Edge/Application/msedge.exe",

                Path(os.environ.get(
                    "PROGRAMFILES",
                    "C:/Program Files"
                )) / "Microsoft/Edge/Application/msedge.exe",

                Path(os.environ.get(
                    "LOCALAPPDATA",
                    ""
                )) / "Microsoft/Edge/Application/msedge.exe"
            ]

            for path in possible_paths:

                if path.exists():

                    subprocess.Popen([str(path)])

                    return "Microsoft Edge успешно открыт."

            edge = shutil.which("msedge")

            if edge:

                subprocess.Popen([edge])

                return "Microsoft Edge успешно открыт."

            subprocess.Popen([
                "cmd", "/c", "start", "", "microsoft-edge:"
            ])

            return "Команда запуска Microsoft Edge отправлена."

        if selected == "steam":

            possible_paths = [

                Path(os.environ.get(
                    "PROGRAMFILES(X86)",
                    "C:/Program Files (x86)"
                )) / "Steam/steam.exe",

                Path(os.environ.get(
                    "PROGRAMFILES",
                    "C:/Program Files"
                )) / "Steam/steam.exe"
            ]

            for path in possible_paths:

                if path.exists():

                    subprocess.Popen([str(path)])

                    return "Steam успешно открыт."

            steam = shutil.which("steam")

            if steam:

                subprocess.Popen([steam])

                return "Steam успешно открыт."

            return "Не удалось найти установленный Steam."

        elif selected == "word":
            possible_paths = [
                Path(os.environ.get(
                    "PROGRAMFILES",
                    "C:/Program Files"
                )) / "Microsoft Office/root/Office16/WINWORD.EXE",
                Path(os.environ.get(
                    "PROGRAMFILES(X86)",
                    "C:/Program Files (x86)"
                )) / "Microsoft Office/root/Office16/WINWORD.EXE",
                Path(os.environ.get(
                    "PROGRAMFILES",
                    "C:/Program Files"
                )) / "Microsoft Office/Office16/WINWORD.EXE",
                Path(os.environ.get(
                    "PROGRAMFILES(X86)",
                    "C:/Program Files (x86)"
                )) / "Microsoft Office/Office16/WINWORD.EXE"
            ]

            for path in possible_paths:
                if path.exists():
                    subprocess.Popen([str(path)])
                    return "Microsoft Word успешно открыт."

            word = shutil.which("WINWORD.EXE")
            if word:
                subprocess.Popen([word])
                return "Microsoft Word успешно открыт."

            subprocess.Popen(
                ["cmd", "/c", "start", "", "winword"],
                creationflags=CREATE_NO_WINDOW
            )
            return "Отправлена команда запуска Microsoft Word."

    except Exception as error:

        return f"Ошибка при запуске программы: {error}"

    return "Не удалось выполнить команду."


# ==========================================
# ОТКРЫТИЕ САЙТОВ
# ==========================================

SITE_TITLES = {
    "https://www.youtube.com": "YouTube",
    "https://www.google.com": "Google",
    "https://vk.com": "ВКонтакте",
    "https://www.twitch.tv": "Twitch",
    "https://discord.com": "Discord",
    "https://store.steampowered.com": "магазин Steam"
}


def open_website(address):

    address = address.strip()

    websites = {
        "youtube": "https://www.youtube.com",
        "ютуб": "https://www.youtube.com",

        "google": "https://www.google.com",
        "гугл": "https://www.google.com",

        "vk": "https://vk.com",
        "вк": "https://vk.com",

        "twitch": "https://www.twitch.tv",
        "твич": "https://www.twitch.tv",

        "discord": "https://discord.com",
        "дискорд": "https://discord.com",

        "steam": "https://store.steampowered.com",
        "стим": "https://store.steampowered.com"
    }

    if address.lower() in websites:

        address = websites[address.lower()]

    if "://" not in address:

        address = "https://" + address

    try:

        parsed = urlparse(address)

        if parsed.scheme not in ("http", "https"):

            return "Разрешены только обычные HTTP и HTTPS сайты."

        if not parsed.hostname:

            return "Не получилось распознать адрес сайта."

        hostname = parsed.hostname.lower()

        if hostname == "localhost" or hostname.endswith(".localhost"):

            return "Открытие локальных адресов запрещено."

        try:

            ip = ipaddress.ip_address(hostname)

            if not ip.is_global:

                return "Открытие локальных и частных IP-адресов запрещено."

        except ValueError:
            pass

        success = webbrowser.open(address)

        if success:

            title = SITE_TITLES.get(address.rstrip("/"), hostname)

            return f"Открываю {title}."

        return "Не удалось открыть сайт."

    except Exception as error:

        return f"Ошибка открытия сайта: {error}"


# ==========================================
# ИНСТРУМЕНТЫ QWEN
# ==========================================

TOOLS = [

    {
        "type": "function",

        "function": {

            "name": "open_app",

            "description": "Открывает программу на компьютере Windows.",

            "parameters": {

                "type": "object",

                "properties": {

                    "app_name": {

                        "type": "string",

                        "enum": [
                            "edge",
                            "steam",
                            "notepad",
                            "calculator",
                            "explorer",
                            "word"
                        ]
                    }
                },

                "required": ["app_name"]
            }
        }
    },

    {
        "type": "function",

        "function": {

            "name": "open_website",

            "description": "Открывает сайт в браузере.",

            "parameters": {

                "type": "object",

                "properties": {

                    "address": {
                        "type": "string"
                    }
                },

                "required": ["address"]
            }
        }
    },

    {
        "type": "function",

        "function": {

            "name": "get_system_info",

            "description": (
                "Возвращает реальные данные о компьютере: загрузку "
                "процессора, оперативную память, видеокарту, температуру, "
                "свободное место на дисках."
            ),

            "parameters": {

                "type": "object",

                "properties": {

                    "metric": {

                        "type": "string",

                        "enum": [
                            "summary",
                            "cpu",
                            "ram",
                            "gpu",
                            "temperature",
                            "disk",
			    "processes"
                        ]
                    }
                },

                "required": ["metric"]
            }
        }
    },

    {
        "type": "function",

        "function": {

            "name": "power_action",

            "description": (
                "Важное действие Windows: выключение, перезагрузка, "
                "спящий режим, выход из системы, блокировка. "
                "Выполняется только после подтверждения пользователя."
            ),

            "parameters": {

                "type": "object",

                "properties": {

                    "action": {

                        "type": "string",

                        "enum": [
                            "shutdown",
                            "restart",
                            "sleep",
                            "logoff",
                            "lock"
                        ]
                    }
                },

                "required": ["action"]
            }
        }
    },

    {
        "type": "function",
        "function": {
            "name": "search_files",
            "description": (
                "Ищет файлы на компьютере пользователя по названию. "
                "Можно искать на рабочем столе, в документах и загрузках."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Название или часть названия файла."
                    },
                    "location": {
                        "type": "string",
                        "enum": [
                            "desktop",
                            "documents",
                            "downloads",
                            "all"
                        ]
                    },
                    "extension": {
                        "type": "string",
                        "description": "Расширение файла, например pdf, docx, py."
                    },
                    "limit": {
                        "type": "integer"
                    }
                },
                "required": ["query", "location"]
            }
        }
    }

]


# ==========================================
# ВЫПОЛНЕНИЕ ИНСТРУМЕНТОВ
# ==========================================

def execute_tool(name, arguments):

    if isinstance(arguments, str):

        arguments = json.loads(arguments)

    if not isinstance(arguments, dict):

        return "Некорректные аргументы инструмента."

    if name == "open_app":

        return open_app(arguments.get("app_name", ""))

    if name == "open_website":

        return open_website(arguments.get("address", ""))

    if name == "get_system_info":

        return get_system_info(arguments.get("metric", "summary"))

    if name == "power_action":

        # Само действие выполняет главное окно после подтверждения
        # (см. AIWorker и Jarvis.on_power_requested)

        return "Действие требует подтверждения пользователя."

    if name == "search_files":
        return search_files(
            query=arguments.get("query", ""),
            location=arguments.get("location", "all"),
            extension=arguments.get("extension", ""),
            limit=arguments.get("limit", 30)
        )

    return "Неизвестный инструмент."


def execute_action(action):

    # Выполняет «быстрое» действие (команда из recognize_action).
    # Вызывается в фоновом потоке.

    kind, target = action

    if kind == "app":
        return open_app(target)

    if kind == "website":
        return open_website(target)

    if kind == "media":
        return control_media(target)

    if kind == "sysinfo":
        return get_system_info(target)

    return "Неизвестное действие."


# ==========================================
# ГОЛОС J.A.R.V.I.S. (СИНТЕЗ РЕЧИ)
# ==========================================

def find_piper():

    voice = BASE_DIR / PIPER_VOICE_FILE

    if not voice.exists():
        return None

    # Вариант 1: установлен через pip install piper-tts

    if importlib.util.find_spec("piper") is not None:

        return ([sys.executable, "-m", "piper"], voice, BASE_DIR)

    # Вариант 2: отдельный piper.exe

    exe = BASE_DIR / PIPER_EXE

    if exe.exists():

        return ([str(exe)], voice, exe.parent)

    return None


class TTSWorker(QThread):

    idle = Signal()

    failed = Signal(str)

    def __init__(self):

        super().__init__()

        self.requests = queue.Queue()

        self.lock = threading.Lock()

        self.pending = 0

        self.generation = 0

        self.alive = True

        self.process = None

        self.executor = ThreadPoolExecutor(max_workers=1)

        self.piper = find_piper()

        self.engine = "piper" if self.piper else "windows"

    # --------- управление ---------

    def speak(self, text):

        text = clean_text_for_speech(text)

        if not text:
            return

        with self.lock:
            self.pending += 1

        self.requests.put(text)

    def is_busy(self):

        with self.lock:
            return self.pending > 0

    def stop(self):

        self.generation += 1

        # Убираем всё, что ещё не начало звучать

        while True:

            try:
                self.requests.get_nowait()
            except queue.Empty:
                break

            self._decrease_pending()

        # Останавливаем голос Windows, если он говорит

        process = self.process

        if process is not None and process.poll() is None:

            try:
                process.kill()
            except Exception:
                pass

    def shutdown(self):

        self.alive = False

        self.stop()

    def _decrease_pending(self):

        with self.lock:

            self.pending = max(0, self.pending - 1)

            finished = self.pending == 0

        if finished:
            self.idle.emit()

    # --------- основной цикл ---------

    def run(self):

        while self.alive:

            try:
                text = self.requests.get(timeout=0.3)
            except queue.Empty:
                continue

            generation = self.generation

            try:

                self.speak_text(text, generation)

            except Exception as error:

                self.failed.emit(str(error))

            finally:

                if self.requests.empty():
                    time.sleep(SPEECH_TAIL_PAUSE)

                self._decrease_pending()

        self.executor.shutdown(wait=False, cancel_futures=True)

    def speak_text(self, text, generation):

        if self.engine == "piper":

            try:

                self.speak_piper(text, generation)

                return

            except Exception as error:

                self.engine = "windows"

                self.failed.emit(
                    "Piper не сработал, перехожу на голос Windows: "
                    f"{error}"
                )

        if generation == self.generation:
            self.speak_windows(text)

    # --------- Piper ---------

    def speak_piper(self, text, generation):

        sentences = split_sentences(text)

        # Все предложения синтезируются по очереди в фоне,
        # пока играет предыдущее — так речь начинается быстрее.

        futures = [
            self.executor.submit(
                self.synthesize_piper,
                sentence,
                generation
            )
            for sentence in sentences
        ]

        try:

            for future in futures:

                audio = future.result()

                if generation != self.generation:
                    break

                if audio:
                    self.play_audio(audio, generation)

        finally:

            for future in futures:
                future.cancel()

    def synthesize_piper(self, sentence, generation):
        if generation != self.generation:
            return None

        command, voice, workdir = self.piper

        text_temp = tempfile.NamedTemporaryFile(
            suffix=".txt",
            delete=False,
            mode="w",
            encoding="utf-8"
        )
        text_temp.write(sentence)
        text_temp.close()

        audio_temp = tempfile.NamedTemporaryFile(
            suffix=".wav",
            delete=False
        )
        audio_temp.close()

        try:
            result = subprocess.run(
                command + [
                    "-m", str(voice),
                    "-c", str(voice) + ".json",
                    "-i", text_temp.name,
                    "-f", audio_temp.name,
                    "--length-scale", "1.0",
                    "--noise-scale", "0.667",
                    "--noise-w-scale", "0.8"
                ],
                capture_output=True,
                cwd=str(workdir),
                creationflags=CREATE_NO_WINDOW,
                timeout=90
            )

            if result.returncode != 0:
                error = result.stderr.decode(
                    "utf-8",
                    errors="ignore"
                )[-500:]
                raise RuntimeError(error.strip() or "ошибка синтеза")

            if os.path.getsize(audio_temp.name) == 0:
                raise RuntimeError("Piper создал пустой WAV-файл")

            with wave.open(audio_temp.name, "rb") as wav:
                return (
                    wav.getframerate(),
                    wav.getnchannels(),
                    wav.getsampwidth(),
                    wav.readframes(wav.getnframes())
                )

        finally:
            for temp_path in (text_temp.name, audio_temp.name):
                try:
                    os.remove(temp_path)
                except OSError:
                    pass

    def play_audio(self, audio, generation):

        rate, channels, width, data = audio

        dtype = {1: "int8", 2: "int16", 4: "int32"}.get(width, "int16")

        step = 2048 * width * channels

        silence = b"\x00" * int(rate * 0.1) * width * channels

        with sd.RawOutputStream(
            samplerate=rate,
            channels=channels,
            dtype=dtype
        ) as stream:

            stream.write(silence)

            for start in range(0, len(data), step):

                if generation != self.generation:

                    try:
                        stream.abort()
                    except Exception:
                        pass

                    return

                stream.write(data[start:start + step])

    # --------- Голос Windows (запасной вариант) ---------

    def speak_windows(self, text):

        script = (
            "[Console]::InputEncoding="
            "[System.Text.Encoding]::UTF8;"
            "Add-Type -AssemblyName System.Speech;"
            "$t=[Console]::In.ReadToEnd();"
            "$s=New-Object System.Speech.Synthesis.SpeechSynthesizer;"
            "$v=$s.GetInstalledVoices()|"
            "Where-Object{$_.VoiceInfo.Culture.Name -like 'ru*'}|"
            "Select-Object -First 1;"
            "if($v){$s.SelectVoice($v.VoiceInfo.Name)};"
            "$s.Speak($t)"
        )

        self.process = subprocess.Popen(
            [
                "powershell",
                "-NoProfile",
                "-ExecutionPolicy", "Bypass",
                "-Command", script
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            creationflags=CREATE_NO_WINDOW
        )

        try:

            self.process.communicate(
                input=text.encode("utf-8"),
                timeout=120
            )

        except subprocess.TimeoutExpired:

            self.process.kill()

        finally:

            self.process = None


# ==========================================
# ГОЛОСОВОЕ РАСПОЗНАВАНИЕ VOSK
# ==========================================

def is_stop_phrase(text):

    # «стоп», «отмена», «джарвис стоп» — короткие команды прерывания

    words = [
        word for word in normalize_voice_text(text).split()
        if not is_wake_word(word)
    ]

    if not words or len(words) > 2:
        return False

    return all(
        word in STOP_WORDS or word in CANCEL_WORDS
        for word in words
    )


class SpeechWorker(QThread):

    # Один поток держит микрофон открытым ВСЁ время и распознаёт речь.
    # Пока J.A.R.V.I.S. говорит (paused = True), обычное распознавание
    # выключено — он не слышит сам себя. Но маленький «слух» на слова
    # «стоп / отмена» остаётся (BARGE_IN_ENABLED), чтобы можно было
    # прервать речь голосом.

    recognized = Signal(str)

    partial = Signal(str)

    stop_heard = Signal(str)

    status_changed = Signal(str)

    # Модель Vosk загружается один раз и дальше используется повторно,
    # поэтому микрофон включается быстро.
    shared_model = None

    def __init__(self):

        super().__init__()

        self.running = False

        self.paused = False

        self.was_paused = False

        self.listening = False

        self.barge_in = BARGE_IN_ENABLED

        self.audio_queue = queue.Queue()

    def stop_listening(self):

        self.running = False

    def audio_callback(self, indata, frames, time_info, status):

        if status:
            pass

        self.audio_queue.put(bytes(indata))

    def check_stop_word(self, stop_recognizer, data):

        # Возвращает услышанное слово прерывания или None

        try:

            if stop_recognizer.AcceptWaveform(data):

                text = json.loads(
                    stop_recognizer.Result()
                ).get("text", "")

            else:

                text = json.loads(
                    stop_recognizer.PartialResult()
                ).get("partial", "")

        except Exception:

            return None

        text = text.strip()

        if text and is_stop_phrase(text):

            stop_recognizer.Reset()

            return text

        return None

    def run(self):

        had_error = False

        try:

            self.running = True

            model_path = (
                Path(__file__).resolve().parent
                / VOSK_MODEL_PATH
            )

            if not model_path.exists():

                had_error = True

                self.status_changed.emit(
                    "ОШИБКА: МОДЕЛЬ VOSK НЕ НАЙДЕНА"
                )

                return

            if SpeechWorker.shared_model is None:

                self.status_changed.emit("ЗАГРУЗКА VOSK...")

                SpeechWorker.shared_model = Model(str(model_path))

            recognizer = KaldiRecognizer(
                SpeechWorker.shared_model,
                SAMPLE_RATE
            )

            # Второй, «узкий» распознаватель: знает только слова
            # прерывания. Работает, пока J.A.R.V.I.S. говорит.

            stop_recognizer = None

            if self.barge_in:

                try:

                    grammar = json.dumps(
                        sorted(
                            word for word in STOP_WORDS | CANCEL_WORDS
                            if re.fullmatch(r"[а-я]+", word)
                        ) + ["[unk]"],
                        ensure_ascii=False
                    )

                    stop_recognizer = KaldiRecognizer(
                        SpeechWorker.shared_model,
                        SAMPLE_RATE,
                        grammar
                    )

                except Exception as error:

                    print(f"[Vosk] Команда «стоп» голосом отключена: {error}")

                    stop_recognizer = None

            devices = sd.query_devices()

            device_id = None

            for i, device in enumerate(devices):

                if MICROPHONE_NAME.lower() in device["name"].lower():

                    if device["max_input_channels"] > 0:

                        device_id = i
                        break

            if device_id is None:

                had_error = True

                self.status_changed.emit(
                    "USB-МИКРОФОН НЕ НАЙДЕН"
                )

                return

            last_partial = ""

            with sd.RawInputStream(
                samplerate=SAMPLE_RATE,
                blocksize=4000,
                device=device_id,
                dtype="int16",
                channels=1,
                callback=self.audio_callback
            ):

                self.listening = True

                self.status_changed.emit("СЛУШАЮ ВАС...")

                while self.running:

                    try:

                        data = self.audio_queue.get(
                            timeout=0.2
                        )

                    except queue.Empty:

                        continue

                    # Пока J.A.R.V.I.S. говорит, обычное распознавание
                    # выключено — слушаем только «стоп» / «отмена»

                    if self.paused:

                        self.was_paused = True

                        if stop_recognizer is not None:

                            word = self.check_stop_word(
                                stop_recognizer,
                                data
                            )

                            if word:
                                self.stop_heard.emit(word)

                        continue

                    if self.was_paused:

                        self.was_paused = False

                        while not self.audio_queue.empty():

                            try:
                                self.audio_queue.get_nowait()
                            except queue.Empty:
                                break

                        recognizer.Reset()

                        if stop_recognizer is not None:
                            stop_recognizer.Reset()

                        last_partial = ""

                        continue

                    if recognizer.AcceptWaveform(data):

                        result = json.loads(
                            recognizer.Result()
                        )

                        text = result.get(
                            "text",
                            ""
                        ).strip()

                        last_partial = ""

                        if text:

                            self.recognized.emit(text)

                    else:

                        # Промежуточный текст — для показа на экране

                        partial = json.loads(
                            recognizer.PartialResult()
                        ).get("partial", "").strip()

                        if partial and partial != last_partial:

                            last_partial = partial

                            self.partial.emit(partial)

            self.listening = False

            if not self.paused:

                final_result = json.loads(
                    recognizer.FinalResult()
                )

                final_text = final_result.get(
                    "text",
                    ""
                ).strip()

                if final_text:

                    self.recognized.emit(final_text)

        except Exception as error:

            had_error = True

            self.status_changed.emit(
                f"ОШИБКА МИКРОФОНА: {error}"
            )

        finally:

            self.running = False

            self.listening = False

            if not had_error:

                self.status_changed.emit("SYSTEM ONLINE")


# ==========================================
# ФОНОВЫЕ ЗАДАЧИ И СТАТИСТИКА СИСТЕМЫ
# ==========================================

class TaskWorker(QThread):

    # Выполняет любую «тяжёлую» функцию в отдельном потоке
    # (запуск программ, системная информация, выключение и т. п.),
    # чтобы окно никогда не зависало.

    done = Signal(int, bool, object)

    def __init__(self, task_id, func):

        super().__init__()

        self.task_id = task_id

        self.func = func

    def run(self):

        try:

            result = self.func()

            self.done.emit(self.task_id, True, result)

        except Exception as error:

            self.done.emit(self.task_id, False, str(error))


class StatsWorker(QThread):

    # Раз в несколько секунд собирает нагрузку CPU / RAM / GPU
    # для индикатора в окне

    updated = Signal(object)

    def __init__(self):

        super().__init__()

        self.running = True

        self.gpu_available = find_nvidia_smi() is not None

    def stop(self):

        self.running = False

    def run(self):

        if psutil is not None:

            try:
                psutil.cpu_percent(interval=None)
            except Exception:
                pass

        tick = 0

        last_gpu = None

        while self.running:

            include_gpu = self.gpu_available and tick % 3 == 0

            try:

                stats = collect_stats(include_gpu)

            except Exception:

                stats = {"cpu": None, "ram": None, "gpu": None}

            if include_gpu:

                last_gpu = stats.get("gpu")

            else:

                stats["gpu"] = last_gpu

            self.updated.emit(stats)

            tick += 1

            end = time.monotonic() + STATS_INTERVAL

            while self.running and time.monotonic() < end:

                time.sleep(0.1)


# ==========================================
# ПОТОК РАБОТЫ ИИ
# ==========================================

class AIWorker(QThread):

    finished_answer = Signal(str, object, int)

    power_requested = Signal(str)

    def __init__(self, history, request_id=0):

        super().__init__()

        self.history = history

        self.request_id = request_id

        self.cancelled = False

    def cancel(self):

        self.cancelled = True

    def send_request(self):

        options = {
            "num_predict": 250,
            "temperature": 0.4
        }

        if OLLAMA_NUM_CTX:
            options["num_ctx"] = OLLAMA_NUM_CTX

        payload = {

            "model": MODEL,

            "messages": self.history,

            "tools": TOOLS,

            "stream": False,

            "think": False,

            "keep_alive": "30m",

            "options": options
        }

        data = json.dumps(payload).encode("utf-8")

        request = urllib.request.Request(
            OLLAMA_URL,
            data=data,
            headers={
                "Content-Type": "application/json"
            }
        )

        with urllib.request.urlopen(
            request,
            timeout=180
        ) as response:

            result = json.loads(
                response.read().decode("utf-8")
            )

        return result.get("message", {})

    def run_tool(self, name, arguments):

        if isinstance(arguments, str):

            try:
                arguments = json.loads(arguments)
            except ValueError:
                return "Некорректные аргументы инструмента."

        if name == "power_action" and isinstance(arguments, dict):

            action = arguments.get("action", "")

            info = POWER_ACTIONS.get(action)

            if info is None:
                return "Неизвестное действие."

            if not info["confirm"]:

                return run_power_action(action)[0]

            # Подтверждение запрашивает главное окно

            self.power_requested.emit(action)

            return (
                "Подтверждение у пользователя запрошено. "
                "Коротко спроси, уверен ли он. Действие ещё не выполнено."
            )

        return execute_tool(name, arguments)

    def run(self):

        try:

            answer = ""

            for _ in range(5):

                message = self.send_request()

                if self.cancelled:
                    return

                tool_calls = message.get(
                    "tool_calls",
                    []
                )

                if not tool_calls:

                    answer = message.get(
                        "content",
                        ""
                    )

                    break

                self.history.append(message)

                for tool_call in tool_calls:

                    function = tool_call.get(
                        "function",
                        {}
                    )

                    name = function.get(
                        "name",
                        ""
                    )

                    arguments = function.get(
                        "arguments",
                        {}
                    )

                    try:

                        result = self.run_tool(
                            name,
                            arguments
                        )

                    except Exception as error:

                        result = f"Ошибка инструмента: {error}"

                    self.history.append({

                        "role": "tool",

                        "tool_name": name,

                        "content": str(result)

                    })

            else:

                answer = (
                    "Я выполнил несколько действий. "
                    "Что-нибудь ещё?"
                )

            if self.cancelled:
                return

            if not answer:

                answer = "Готово."

            # Ответ J.A.R.V.I.S. сохраняется в историю,
            # чтобы Qwen помнил весь диалог

            self.history.append({
                "role": "assistant",
                "content": answer
            })

            self.finished_answer.emit(
                answer,
                self.history,
                self.request_id
            )

        except urllib.error.HTTPError as error:

            if not self.cancelled:

                self.finished_answer.emit(
                    f"Ollama вернула ошибку {error.code}. "
                    f"Проверь, установлена ли модель {MODEL}.",
                    self.history,
                    self.request_id
                )

        except urllib.error.URLError:

            if not self.cancelled:

                self.finished_answer.emit(
                    "Не могу подключиться к Ollama. "
                    "Проверь, запущена ли Ollama.",
                    self.history,
                    self.request_id
                )

        except Exception as error:

            if not self.cancelled:

                self.finished_answer.emit(
                    f"Произошла ошибка: {error}",
                    self.history,
                    self.request_id
                )


# ==========================================
# РЕАКТОР JARVIS
# ==========================================

# Параметры каждого состояния реактора:
#   bright — яркость, spin — скорость вращения (градусов в секунду),
#   amp — размах «дыхания» ядра, freq — частота дыхания (рад/с),
#   color — основной цвет, ripples — волны от ядра (слушаю),
#   arcs — вращающиеся дуги (размышляю)

REACTOR_STATES = {

    "idle": {
        "bright": 0.62, "spin": 35.0, "amp": 1.2, "freq": 1.7,
        "color": (0, 200, 255), "ripples": 0.0, "arcs": 0.0
    },

    "listening": {
        "bright": 1.0, "spin": 75.0, "amp": 2.0, "freq": 3.2,
        "color": (90, 245, 255), "ripples": 1.0, "arcs": 0.0
    },

    "thinking": {
        "bright": 0.92, "spin": 120.0, "amp": 2.5, "freq": 6.0,
        "color": (120, 160, 255), "ripples": 0.0, "arcs": 1.0
    },

    "speaking": {
        "bright": 1.0, "spin": 200.0, "amp": 4.0, "freq": 11.7,
        "color": (0, 229, 255), "ripples": 0.0, "arcs": 0.0
    },

    "sleep": {
        "bright": 0.28, "spin": 8.0, "amp": 1.5, "freq": 0.8,
        "color": (70, 110, 140), "ripples": 0.0, "arcs": 0.0
    }
}


class Reactor(QWidget):

    def __init__(self):

        super().__init__()

        self.state = "idle"

        # Текущие (плавно меняющиеся) значения параметров

        start = REACTOR_STATES["idle"]

        self.bright = start["bright"]

        self.spin = start["spin"]

        self.amp = start["amp"]

        self.freq = start["freq"]

        self.ripples = start["ripples"]

        self.arcs = start["arcs"]

        self.color = list(start["color"])

        self.angle = 0.0

        self.arc_angle = 0.0

        self.phase = 0.0

        self.ripple_phase = 0.0

        self.last_time = time.monotonic()

        self.setMinimumSize(180, 180)

        self.timer = QTimer(self)

        self.timer.timeout.connect(
            self.rotate
        )

        self.timer.start(16)

    def set_state(self, state):

        if state not in REACTOR_STATES:
            state = "idle"

        self.state = state

    def set_speaking(self, speaking):

        # Оставлено для совместимости со старым кодом

        self.set_state("speaking" if speaking else "idle")

    def rotate(self):

        now = time.monotonic()

        dt = min(0.1, max(0.001, now - self.last_time))

        self.last_time = now

        target = REACTOR_STATES[self.state]

        # Плавный переход к параметрам нового состояния

        k = 1.0 - math.exp(-dt * 5.0)

        self.bright += (target["bright"] - self.bright) * k

        self.spin += (target["spin"] - self.spin) * k

        self.amp += (target["amp"] - self.amp) * k

        self.freq += (target["freq"] - self.freq) * k

        self.ripples += (target["ripples"] - self.ripples) * k

        self.arcs += (target["arcs"] - self.arcs) * k

        for i in range(3):

            self.color[i] += (target["color"][i] - self.color[i]) * k

        self.angle = (self.angle + self.spin * dt) % 360

        self.arc_angle = (self.arc_angle - self.spin * 1.6 * dt) % 360

        self.phase += self.freq * dt

        self.ripple_phase = (self.ripple_phase + dt * 0.55) % 1.0

        self.update()

    def tint(self, alpha=255):

        return QColor(
            int(self.color[0]),
            int(self.color[1]),
            int(self.color[2]),
            max(0, min(255, int(alpha * self.bright)))
        )

    def paintEvent(self, event):

        painter = QPainter(self)

        painter.setRenderHint(
            QPainter.RenderHint.Antialiasing
        )

        center_x = self.width() / 2

        center_y = self.height() / 2

        scale = min(self.width(), self.height()) / 180.0

        painter.translate(
            center_x,
            center_y
        )

        painter.scale(scale, scale)

        # Мягкое свечение

        glow = QRadialGradient(QPointF(0, 0), 92)

        glow.setColorAt(0.0, self.tint(70))

        glow.setColorAt(0.55, self.tint(24))

        glow.setColorAt(1.0, self.tint(0))

        painter.setPen(Qt.PenStyle.NoPen)

        painter.setBrush(QBrush(glow))

        painter.drawEllipse(QPointF(0, 0), 92, 92)

        painter.setBrush(Qt.BrushStyle.NoBrush)

        # Кольца

        painter.setPen(
            QPen(QColor(8, 127, 189, int(255 * self.bright)), 2)
        )

        painter.drawEllipse(
            -65,
            -65,
            130,
            130
        )

        painter.setPen(
            QPen(QColor(0, 200, 255, int(255 * self.bright)), 2)
        )

        painter.drawEllipse(
            -48,
            -48,
            96,
            96
        )

        # Вращающиеся «спицы»

        painter.save()

        painter.rotate(self.angle)

        painter.setPen(
            QPen(self.tint(255), 3)
        )

        for i in range(8):

            painter.drawLine(
                0,
                -75,
                0,
                -50
            )

            painter.rotate(45)

        painter.restore()

        # Размышление: дуги, бегущие в обратную сторону

        if self.arcs > 0.02:

            pen = QPen(self.tint(230 * self.arcs), 3)

            pen.setCapStyle(Qt.PenCapStyle.RoundCap)

            painter.setPen(pen)

            rect = QRectF(-57, -57, 114, 114)

            for i in range(3):

                start = (self.arc_angle + i * 120) % 360

                painter.drawArc(
                    rect,
                    int(start * 16),
                    int(55 * 16)
                )

        # Прослушивание: волны от ядра

        if self.ripples > 0.02:

            for i in range(2):

                t = (self.ripple_phase + i * 0.5) % 1.0

                radius = 32 + t * 40

                painter.setPen(
                    QPen(self.tint(190 * (1.0 - t) * self.ripples), 2)
                )

                painter.drawEllipse(
                    QPointF(0, 0),
                    radius,
                    radius
                )

        # Ядро: «дышит» с частотой, зависящей от состояния

        radius = 28 + self.amp * math.sin(self.phase)

        painter.setPen(
            QPen(self.tint(255), 3)
        )

        painter.setBrush(
            QColor(6, 59, 86)
        )

        painter.drawEllipse(
            QPointF(0, 0),
            radius,
            radius
        )

        painter.setPen(Qt.PenStyle.NoPen)

        painter.setBrush(
            self.tint(255)
        )

        painter.drawEllipse(
            -8,
            -8,
            16,
            16
        )

        painter.end()


class SystemBar(QWidget):

    # Компактный индикатор нагрузки системы: CPU, RAM, GPU

    def __init__(self):

        super().__init__()

        self.setFixedHeight(22)

        self.setMinimumWidth(380)

        self.targets = {"cpu": None, "ram": None, "gpu": None}

        self.values = {"cpu": 0.0, "ram": 0.0, "gpu": 0.0}

        self.timer = QTimer(self)

        self.timer.timeout.connect(self.animate)

        self.timer.start(40)

    def set_stats(self, stats):

        for key in ("cpu", "ram", "gpu"):

            self.targets[key] = stats.get(key)

    def animate(self):

        changed = False

        for key, target in self.targets.items():

            goal = 0.0 if target is None else float(target)

            diff = goal - self.values[key]

            if abs(diff) > 0.05:

                self.values[key] += diff * 0.18

                changed = True

        if changed:
            self.update()

    def paintEvent(self, event):

        painter = QPainter(self)

        painter.setRenderHint(
            QPainter.RenderHint.Antialiasing
        )

        font = QFont("Arial", 8)

        font.setBold(True)

        painter.setFont(font)

        names = (("cpu", "CPU"), ("ram", "RAM"), ("gpu", "GPU"))

        slot = self.width() / len(names)

        for index, (key, label) in enumerate(names):

            left = index * slot

            target = self.targets[key]

            available = target is not None

            value = max(0.0, min(100.0, self.values[key]))

            if not available:
                color = QColor("#3a4a58")
            elif value >= 85:
                color = QColor("#ff5a5a")
            elif value >= 60:
                color = QColor("#ffb020")
            else:
                color = QColor("#00c8ff")

            painter.setPen(QColor("#5d8aa3"))

            painter.drawText(
                QRectF(left + 6, 0, 30, self.height()),
                Qt.AlignmentFlag.AlignVCenter
                | Qt.AlignmentFlag.AlignLeft,
                label
            )

            bar = QRectF(left + 38, 7, slot - 96, 8)

            painter.setPen(Qt.PenStyle.NoPen)

            painter.setBrush(QColor("#13212e"))

            painter.drawRoundedRect(bar, 4, 4)

            if available and value > 0.5:

                filled = QRectF(
                    bar.left(),
                    bar.top(),
                    max(8.0, bar.width() * value / 100.0),
                    bar.height()
                )

                painter.setBrush(color)

                painter.drawRoundedRect(filled, 4, 4)

            painter.setPen(color)

            painter.drawText(
                QRectF(bar.right() + 4, 0, 44, self.height()),
                Qt.AlignmentFlag.AlignVCenter
                | Qt.AlignmentFlag.AlignLeft,
                f"{int(round(value))}%" if available else "—"
            )

        painter.end()


# ==========================================
# ГЛАВНОЕ ОКНО
# ==========================================

class MemoryDialog(QDialog):

    def __init__(self, jarvis):

        super().__init__(jarvis)

        self.jarvis = jarvis

        self.setWindowTitle("Память J.A.R.V.I.S.")

        self.resize(700, 500)

        layout = QVBoxLayout(self)

        layout.setContentsMargins(18, 18, 18, 18)

        layout.setSpacing(12)

        hint = QLabel(
            "Всё, что J.A.R.V.I.S. помнит о вас. "
            "Можно добавить, изменить (двойной щелчок) или удалить запись."
        )

        hint.setWordWrap(True)

        layout.addWidget(hint)

        self.list = QListWidget()

        self.list.itemDoubleClicked.connect(
            lambda _item: self.edit_fact()
        )

        layout.addWidget(self.list, 1)

        row = QHBoxLayout()

        add_button = QPushButton("Добавить")
        add_button.clicked.connect(self.add_fact)

        edit_button = QPushButton("Изменить")
        edit_button.clicked.connect(self.edit_fact)

        delete_button = QPushButton("Удалить")
        delete_button.clicked.connect(self.delete_fact)

        clear_button = QPushButton("Очистить всё")
        clear_button.clicked.connect(self.clear_all)

        close_button = QPushButton("Закрыть")
        close_button.clicked.connect(self.accept)

        for button in (
            add_button, edit_button, delete_button,
            clear_button, close_button
        ):
            row.addWidget(button)

        layout.addLayout(row)

        self.reload()

    def reload(self):

        self.list.clear()

        for fact in self.jarvis.memory:

            item = QListWidgetItem(
                f"[{fact['category']}]  {fact['text']}"
            )

            item.setData(Qt.ItemDataRole.UserRole, fact["id"])

            self.list.addItem(item)

    def selected_fact(self):

        item = self.list.currentItem()

        if item is None:
            return None

        fact_id = item.data(Qt.ItemDataRole.UserRole)

        for fact in self.jarvis.memory:

            if fact["id"] == fact_id:
                return fact

        return None

    def add_fact(self):

        text, ok = QInputDialog.getText(
            self,
            "Добавить в память",
            "Что запомнить?"
        )

        text = text.strip()

        if ok and text:

            self.jarvis.memory_add_fact(text)

            self.reload()

    def edit_fact(self):

        fact = self.selected_fact()

        if fact is None:
            return

        text, ok = QInputDialog.getText(
            self,
            "Изменить запись",
            "Новый текст:",
            QLineEdit.EchoMode.Normal,
            fact["text"]
        )

        text = text.strip()

        if ok and text:

            self.jarvis.memory_update_fact(fact["id"], text)

            self.reload()

    def delete_fact(self):

        fact = self.selected_fact()

        if fact is None:
            return

        self.jarvis.memory_delete_fact(fact["id"])

        self.reload()

    def clear_all(self):

        if not self.jarvis.memory:
            return

        answer = QMessageBox.question(
            self,
            "Очистить память",
            "Удалить ВСЁ, что J.A.R.V.I.S. помнит о вас?\n"
            "Это действие нельзя отменить.",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )

        if answer == QMessageBox.StandardButton.Yes:

            self.jarvis.memory_clear()

            self.reload()


MSG_ASK_REMEMBER = "Что именно запомнить?"

MSG_ASK_FORGET = "Что именно забыть?"

# Что дописать к ответу на уточняющий вопрос
CLARIFY_PREFIX = {
    "open": "открой",
    "remember": "запомни",
    "forget": "забудь"
}

REPEAT_RE = re.compile(
    r"^(?:повтори\w*(?: (?:это|команду|действие|последнее))?"
    r"(?: еще раз)?|еще раз|сделай (?:это )?(?:еще раз|снова|опять)|"
    r"то же самое|и снова|снова)$"
)

# Цвет надписи состояния под реактором
STATE_COLORS = {
    "idle": "#00cfff",
    "listening": "#7df9ff",
    "thinking": "#8fb0ff",
    "speaking": "#00e5ff",
    "sleep": "#4a6a80"
}

MIC_ACTIVE_STYLE = """
    QPushButton {
        background-color: #c62828;
    }
    QPushButton:hover {
        background-color: #e53935;
    }
"""

VOICE_OFF_STYLE = """
    QPushButton {
        background-color: #3a4a58;
    }
    QPushButton:hover {
        background-color: #4d6173;
    }
"""


class Jarvis(QMainWindow):

    def __init__(self):

        super().__init__()

        self.history = [

            {
                "role": "system",
                "content": SYSTEM_PROMPT
            }

        ]

        self.worker = None

        self.speech_worker = None

        self.voice_enabled = VOICE_ENABLED

        # --- Голосовой режим ---
        # standby — ждёт слово «Джарвис»
        # active  — идёт диалог, слово «Джарвис» не нужно
        # sleep   — «Джарвис, отдохни»: слушает только «проснись»

        self.mode = "standby"

        self.active_deadline = None

        # Ожидание ответа пользователя:
        # {"type": "confirm", "action": ..., "deadline": ...} — подтверждение
        # {"type": "clarify", "kind": ..., "deadline": ...}  — уточнение

        self.pending = None

        self.scheduled_power = False

        self.power_deadline = 0.0

        self.active_request = None

        self.input_queue = deque(maxlen=3)

        self.recent_actions = deque(maxlen=6)

        self.last_action = None

        self._status_override = None

        self._tasks = {}

        self._task_seq = 0

        self._request_seq = 0

        self._threads = []

        # --- Чаты и постоянная память (SQLite) ---

        self.db = DatabaseWorker()

        self.db.failed.connect(self.on_db_failed)

        self._db_error_shown = False

        self.current_chat_id = None

        self._pending_chat_id = None

        self.memory = []

        self.search_timer = QTimer(self)

        self.search_timer.setSingleShot(True)

        self.search_timer.setInterval(250)

        self.search_timer.timeout.connect(self.refresh_chat_list)

        self.tts = TTSWorker()

        self.tts.idle.connect(self.on_tts_idle)

        self.tts.failed.connect(self.on_tts_failed)

        self.tts.start()

        self.setWindowTitle("J.A.R.V.I.S.")

        self.resize(1150, 780)

        self.setStyleSheet("""

            QMainWindow {
                background-color: #080e16;
            }

            QDialog {
                background-color: #080e16;
            }

            QMessageBox QLabel {
                color: #d9f5ff;
            }

            QListWidget {
                background-color: transparent;
                color: #d9f5ff;
                border: none;
                font-size: 13px;
                outline: 0;
            }

            QListWidget::item {
                padding: 10px 8px;
                border-radius: 8px;
            }

            QListWidget::item:hover {
                background-color: #101d2a;
            }

            QListWidget::item:selected {
                background-color: #0b3a55;
                color: white;
            }

            QLabel {
                color: #00cfff;
            }

            QTextEdit {
                background-color: #0d1722;
                color: #d9f5ff;
                border: 1px solid #123b50;
                border-radius: 10px;
                padding: 12px;
                font-size: 14px;
            }

            QLineEdit {
                background-color: #101d2a;
                color: white;
                border: 1px solid #087fbd;
                border-radius: 8px;
                padding: 12px;
                font-size: 14px;
            }

            QPushButton {
                background-color: #087fbd;
                color: white;
                border: none;
                border-radius: 8px;
                padding: 12px 22px;
                font-size: 14px;
                font-weight: bold;
            }

            QPushButton:hover {
                background-color: #00a9e8;
            }

            QPushButton:disabled {
                background-color: #263746;
                color: #778899;
            }

        """)

        central = QWidget()

        self.setCentralWidget(central)

        root = QHBoxLayout(central)

        root.setContentsMargins(0, 0, 0, 0)

        root.setSpacing(0)

        self.sidebar = self.build_sidebar()

        root.addWidget(self.sidebar)

        content = QWidget()

        root.addWidget(content, 1)

        layout = QVBoxLayout(content)

        layout.setContentsMargins(
            25,
            20,
            25,
            20
        )

        layout.setSpacing(15)

        title = QLabel("J.A.R.V.I.S.")

        title.setAlignment(
            Qt.AlignmentFlag.AlignCenter
        )

        title.setFont(
            QFont(
                "Arial",
                25,
                QFont.Weight.Bold
            )
        )

        subtitle = QLabel("PERSONAL AI ASSISTANT")

        subtitle.setAlignment(
            Qt.AlignmentFlag.AlignCenter
        )

        subtitle.setFont(
            QFont("Arial", 9)
        )

        self.menu_button = QPushButton("☰")

        self.menu_button.setFixedSize(46, 46)

        self.menu_button.setToolTip("Чаты")

        self.menu_button.setStyleSheet(
            "padding: 0px; font-size: 20px;"
        )

        self.menu_button.clicked.connect(self.toggle_sidebar)

        header_spacer = QWidget()

        header_spacer.setFixedSize(46, 46)

        header = QHBoxLayout()

        header.addWidget(
            self.menu_button,
            alignment=Qt.AlignmentFlag.AlignTop
        )

        header.addWidget(title, 1)

        header.addWidget(header_spacer)

        layout.addLayout(header)

        layout.addWidget(subtitle)

        self.reactor = Reactor()

        layout.addWidget(
            self.reactor,
            alignment=Qt.AlignmentFlag.AlignCenter
        )

        self.status = QLabel("SYSTEM ONLINE")

        self.status.setAlignment(
            Qt.AlignmentFlag.AlignCenter
        )

        layout.addWidget(self.status)

        # Подсказка по текущему режиму

        self.hint_label = QLabel("")

        self.hint_label.setAlignment(
            Qt.AlignmentFlag.AlignCenter
        )

        self.hint_label.setStyleSheet(
            "color: #5d8aa3; font-size: 12px;"
        )

        layout.addWidget(self.hint_label)

        # Распознанная речь (серым — пока говорите, белым — итог)

        self.heard_label = QLabel("")

        self.heard_label.setAlignment(
            Qt.AlignmentFlag.AlignCenter
        )

        self.heard_label.setWordWrap(True)

        self.heard_label.setMinimumHeight(22)

        layout.addWidget(self.heard_label)

        self.heard_timer = QTimer(self)

        self.heard_timer.setSingleShot(True)

        self.heard_timer.timeout.connect(self.clear_heard)

        # Индикатор нагрузки системы

        self.system_bar = SystemBar()

        layout.addWidget(
            self.system_bar,
            alignment=Qt.AlignmentFlag.AlignCenter
        )

        self.chat = QTextEdit()

        self.chat.setReadOnly(True)

        layout.addWidget(
            self.chat,
            1
        )

        self.add_message(
            "J.A.R.V.I.S.",
            "Система запущена. К вашим услугам.",
            save=False
        )

        if self.tts.engine != "piper":

            self.add_message(
                "СИСТЕМА",
                "Сейчас используется обычный голос Windows. "
                "Для естественного голоса установите Piper "
                "и положите файл голоса в папку voices.",
                save=False
            )

        # Нижняя панель

        bottom = QHBoxLayout()

        self.input = QLineEdit()

        self.input.setPlaceholderText(
            "Введите сообщение..."
        )

        self.input.returnPressed.connect(
            self.send_message
        )

        self.mic_button = QPushButton("🎤")

        self.mic_button.setFixedWidth(65)

        self.mic_button.setToolTip(
            "Включить / выключить микрофон "
            "(режим ожидания: скажите «Джарвис»)"
        )

        self.mic_button.clicked.connect(
            self.toggle_microphone
        )

        self.voice_button = QPushButton("🔊")

        self.voice_button.setFixedWidth(65)

        self.voice_button.setToolTip(
            "Включить / выключить голос J.A.R.V.I.S. "
            "(Esc — прервать речь)"
        )

        self.voice_button.clicked.connect(
            self.toggle_voice
        )

        self.send_button = QPushButton("ОТПРАВИТЬ")

        self.send_button.clicked.connect(
            self.send_message
        )

        bottom.addWidget(
            self.input,
            1
        )

        bottom.addWidget(
            self.mic_button
        )

        bottom.addWidget(
            self.voice_button
        )

        bottom.addWidget(
            self.send_button
        )

        layout.addLayout(bottom)

        # Клавиша Esc прерывает речь J.A.R.V.I.S.

        stop_shortcut = QShortcut(QKeySequence("Esc"), self)

        stop_shortcut.activated.connect(self.stop_all)

        self.update_voice_button()

        # Таймер состояния: конец диалога, ожидание подтверждения,
        # очистка завершённых потоков

        self.tick_timer = QTimer(self)

        self.tick_timer.setInterval(500)

        self.tick_timer.timeout.connect(self.on_tick)

        self.tick_timer.start()

        # Индикатор нагрузки системы (в фоновом потоке)

        self.stats_worker = StatsWorker()

        self.stats_worker.updated.connect(self.on_stats)

        self.stats_worker.start()

        self.refresh_status()

        self.start_storage()

        QTimer.singleShot(
            600,
            lambda: self.speak("Система запущена. К вашим услугам.")
        )

        # Режим ожидания: микрофон включается сам

        if AUTO_LISTEN:

            QTimer.singleShot(1500, self.auto_start_microphone)

    # ======================================
    # СООБЩЕНИЯ
    # ======================================

    def add_message(self, author, message, save=True):

        if save:

            self.save_message(author, message)

        safe_message = (
            str(message)
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
            .replace("\n", "<br>")
        )

        color = (
            "#00cfff"
            if author == "J.A.R.V.I.S."
            else "#ffffff"
        )

        self.chat.append(
            f'<span style="color:{color};">'
            f'<b>{author}</b></span><br>'
            f'{safe_message}<br><br>'
        )

        scrollbar = self.chat.verticalScrollBar()

        scrollbar.setValue(
            scrollbar.maximum()
        )

    # ======================================
    # СТАТУС И СОСТОЯНИЯ
    # ======================================

    def mic_is_on(self):

        return (
            self.speech_worker is not None
            and self.speech_worker.isRunning()
            and self.speech_worker.running
        )

    def is_speaking(self):

        return self.voice_enabled and self.tts.is_busy()

    def current_state(self):

        if self.is_busy():
            return "thinking"

        if self.is_speaking():
            return "speaking"

        if self.mic_is_on():

            if self.mode == "sleep":
                return "sleep"

            if self.mode == "active":
                return "listening"

        return "idle"

    def state_texts(self, state):

        if state == "thinking":

            return (
                "J.A.R.V.I.S. THINKING...",
                "«Стоп» или Esc — отменить"
            )

        if state == "speaking":

            return (
                "J.A.R.V.I.S. ГОВОРИТ...",
                "«Стоп» или Esc — прервать речь"
            )

        if state == "listening":

            if self.pending and self.pending["type"] == "confirm":

                return (
                    "ЖДУ ПОДТВЕРЖДЕНИЯ",
                    "Скажите «да» или «нет»"
                )

            if self.pending:

                return (
                    "СЛУШАЮ ВАС...",
                    "Уточните ответ или скажите «отмена»"
                )

            return (
                "СЛУШАЮ ВАС...",
                "Диалог активен — слово «Джарвис» не нужно. "
                "«Отмена» — закончить"
            )

        if state == "sleep":

            return (
                "СПЯЩИЙ РЕЖИМ",
                "Скажите «Джарвис, проснись»"
            )

        if self.mic_is_on():

            if self.pending and self.pending["type"] == "confirm":

                return (
                    "ЖДУ ПОДТВЕРЖДЕНИЯ",
                    "Скажите «да» или «нет»"
                )

            return (
                "ОЖИДАНИЕ",
                "Скажите «Джарвис», чтобы начать"
            )

        return (
            "SYSTEM ONLINE",
            "Микрофон выключен — нажмите 🎤 для голосового режима"
        )

    def refresh_status(self):

        state = self.current_state()

        self.reactor.set_state(state)

        text, hint = self.state_texts(state)

        override = self._status_override

        if override is not None:

            override_text, deadline = override

            if deadline is not None and time.monotonic() > deadline:

                self._status_override = None

            else:

                text = override_text

                hint = ""

        self.status.setText(text)

        self.status.setStyleSheet(
            f"color: {STATE_COLORS.get(state, '#00cfff')};"
        )

        self.hint_label.setText(hint)

    def flash_status(self, text):

        self._status_override = (text, time.monotonic() + 2.5)

        self.refresh_status()

        QTimer.singleShot(2600, self.refresh_status)

    def set_mode(self, mode):

        self.mode = mode

        if mode == "active":

            self.active_deadline = (
                time.monotonic() + CONVERSATION_TIMEOUT
            )

        else:

            self.active_deadline = None

            self.pending = None

        self.refresh_status()

    def set_pending(self, pending):

        # Ожидаем ответ пользователя («да / нет» или уточнение)

        if self.mic_is_on() and self.mode != "active":
            self.set_mode("active")

        self.pending = pending

        self.update_deadlines()

        self.refresh_status()

    def update_deadlines(self):

        # Таймеры «диалог закончился» и «время подтверждения вышло»
        # запускаются только когда J.A.R.V.I.S. закончил и думать, и говорить

        if self.is_busy() or self.is_speaking():

            self.active_deadline = None

            return

        now = time.monotonic()

        if self.mode == "active" and self.active_deadline is None:

            self.active_deadline = now + CONVERSATION_TIMEOUT

        if self.pending and self.pending.get("deadline") is None:

            self.pending["deadline"] = now + CONFIRM_TIMEOUT

        self.process_queue()

    def process_queue(self):

        # Фразы, сказанные, пока J.A.R.V.I.S. был занят

        if (
            self.input_queue
            and not self.is_busy()
            and not self.is_speaking()
        ):

            text = self.input_queue.popleft()

            self.handle_input(text, voice=True)

    def on_tick(self):

        self._threads = [
            thread for thread in self._threads
            if not thread.isFinished()
        ]

        if self.scheduled_power and time.monotonic() > self.power_deadline:
            self.scheduled_power = False

        if self.is_busy() or self.is_speaking():

            self.active_deadline = None

            return

        self.update_deadlines()

        now = time.monotonic()

        pending = self.pending

        if (
            pending
            and pending.get("deadline") is not None
            and now > pending["deadline"]
        ):

            self.pending = None

            if pending["type"] == "confirm":

                self.say(
                    "Время ожидания истекло. Действие отменено."
                )

            self.refresh_status()

            return

        if (
            WAKE_WORD_ENABLED
            and self.mode == "active"
            and self.pending is None
            and self.active_deadline is not None
            and now > self.active_deadline
        ):

            self.set_mode("standby")

            self.flash_status("ВОЗВРАТ В РЕЖИМ ОЖИДАНИЯ")

    def on_stats(self, stats):

        self.system_bar.set_stats(stats)

    def track_thread(self, thread):

        self._threads.append(thread)

    # ======================================
    # РАСПОЗНАННАЯ РЕЧЬ НА ЭКРАНЕ
    # ======================================

    def show_heard(self, text, final=True, dim=False):

        safe = (
            str(text)
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
        )

        if final and not dim:

            html_text = f'<span style="color:#ffffff;">🎤 {safe}</span>'

        else:

            html_text = (
                f'<span style="color:#6f8da0;"><i>🎤 {safe}</i></span>'
            )

        self.heard_label.setText(html_text)

        self.heard_timer.start(4500 if final else 6000)

    def clear_heard(self):

        self.heard_label.setText("")

    # ======================================
    # ФОНОВЫЕ ЗАДАЧИ
    # ======================================

    def start_task(self, func, callback):

        # func выполняется в отдельном потоке,
        # callback(result) — потом, в основном потоке окна

        self._task_seq += 1

        task_id = self._task_seq

        worker = TaskWorker(task_id, func)

        self._tasks[task_id] = (worker, callback)

        worker.done.connect(self.on_task_done)

        self.track_thread(worker)

        worker.start()

        self.refresh_status()

    def on_task_done(self, task_id, ok, payload):

        entry = self._tasks.pop(task_id, None)

        if entry is None:
            return

        callback = entry[1]

        if not ok:

            self.add_message(
                "СИСТЕМА",
                f"Ошибка выполнения команды: {payload}",
                save=False
            )

        else:

            try:

                callback(payload)

            except Exception as error:

                self.add_message(
                    "СИСТЕМА",
                    f"Ошибка обработки результата: {error}",
                    save=False
                )

        self.refresh_status()

        self.update_deadlines()

    # ======================================
    # ГОЛОС J.A.R.V.I.S.
    # ======================================

    def speak(self, text):

        if not self.voice_enabled:

            self.update_deadlines()

            return

        # Пока J.A.R.V.I.S. говорит, микрофон его не слушает
        # (слушает только «стоп» / «отмена»)

        self.set_mic_paused(True)

        self.tts.speak(text)

        # Если текст оказался пустым после очистки, говорить нечего —
        # микрофон нужно сразу вернуть

        if not self.tts.is_busy():
            self.set_mic_paused(False)

        self.refresh_status()

    def say(self, text, save=False):

        # Короткая реплика J.A.R.V.I.S.: показать в чате и озвучить

        self.add_message("J.A.R.V.I.S.", text, save=save)

        self.speak(text)

        self.refresh_status()

    def set_mic_paused(self, paused):

        if self.speech_worker is not None:

            self.speech_worker.paused = paused

    def on_tts_idle(self):

        if not self.tts.is_busy():

            self.set_mic_paused(False)

            self.update_deadlines()

        self.refresh_status()

    def on_tts_failed(self, error):

        self.add_message(
            "СИСТЕМА",
            f"Ошибка голоса: {error}"
        )

    def stop_speaking(self):

        self.tts.stop()

        self.set_mic_paused(False)

        self.refresh_status()

    def cancel_request(self):

        # Отмена запроса к Qwen: ответ, когда придёт, будет выброшен

        worker = self.worker

        if worker is None:
            return False

        self.active_request = None

        worker.cancel()

        self.worker = None

        if self.history and self.history[-1].get("role") == "user":
            self.history.pop()

        self.send_button.setDisabled(False)

        self.input.setDisabled(False)

        return True

    def stop_all(self):

        # Esc или голосовое «стоп»: замолчать и отменить текущий запрос

        self.tts.stop()

        self.set_mic_paused(False)

        self.cancel_request()

        self.input_queue.clear()

        self.refresh_status()

        self.update_deadlines()

    def update_voice_button(self):

        if self.voice_enabled:

            self.voice_button.setText("🔊")

            self.voice_button.setStyleSheet("")

        else:

            self.voice_button.setText("🔇")

            self.voice_button.setStyleSheet(VOICE_OFF_STYLE)

    def toggle_voice(self):

        self.voice_enabled = not self.voice_enabled

        if not self.voice_enabled:

            self.tts.stop()

            self.set_mic_paused(False)

        self.update_voice_button()

        self.refresh_status()

    # ======================================
    # ЕДИНАЯ ОБРАБОТКА ВВОДА (ГОЛОС И КЛАВИАТУРА)
    # ======================================

    def handle_stop_cancel(self, control):

        # «Стоп» и «Отмена». Возвращает True, если команда обработана.
        # Если «стоп» нечего останавливать, он остаётся командой
        # для музыки («пауза»), как и раньше.

        busy = self.is_busy() or self.is_speaking()

        consumed = False

        if busy:

            self.stop_all()

            consumed = True

        if control == "cancel" or not busy:

            cleared = False

            if self.pending:

                self.pending = None

                cleared = True

            if self.scheduled_power:

                self.cancel_scheduled_power()

                consumed = True

            elif cleared:

                consumed = True

                self.say("Отменено.")

        if control == "cancel" and not consumed:

            if self.mode == "active" and self.mic_is_on():

                self.set_mode("standby")

                self.say("Хорошо.")

            else:

                self.say("Нечего отменять.")

            consumed = True

        self.refresh_status()

        return consumed

    def handle_input(self, text, voice=False):

        # Единая точка входа: сюда попадает и распознанная речь
        # (без слова «Джарвис»), и текст, набранный на клавиатуре.

        text = text.strip()

        if not text:
            return

        control = parse_control_command(text)

        # --- Управление самим помощником ---

        if control == "sleep":

            if not self.mic_is_on():

                self.say(
                    "Режим ожидания работает с включённым микрофоном."
                )

                return

            self.stop_all()

            self.set_mode("sleep")

            self.say(
                "Хорошо, отдыхаю. Скажите «Джарвис, проснись», "
                "когда понадоблюсь."
            )

            return

        if control == "wake":

            if self.mode == "sleep":

                self.set_mode("active")

                self.say("Я здесь. Слушаю вас.")

            else:

                self.say("Я не сплю.")

            return

        if control in ("stop", "cancel"):

            if self.handle_stop_cancel(control):
                return

        original = text

        # --- Ответ на вопрос «Вы уверены?» или на уточнение ---

        pending = self.pending

        if pending:

            if pending["type"] == "confirm":

                answer = parse_yes_no(text)

                self.pending = None

                if answer == "yes":

                    self.execute_pending_power(pending["action"])

                    return

                if answer == "no":

                    self.say("Хорошо, отменяю.")

                    return

                # Пользователь заговорил о другом — подтверждение сброшено

            else:

                self.pending = None

                prefix = CLARIFY_PREFIX.get(pending.get("kind"), "")

                if prefix:
                    text = prefix + " " + text

        # --- Сообщение пользователя ---

        self.ensure_chat(original)

        self.add_message(
            "ВЫ",
            original
        )

        self.refresh_chat_list()

        # Если J.A.R.V.I.S. ещё говорит, а ты написал новое сообщение,
        # старая речь прерывается.

        self.tts.stop()

        # --- Команды памяти (без Qwen) ---

        memory_reply = self.handle_memory_command(text)

        if memory_reply is not None:

            if memory_reply == MSG_ASK_REMEMBER:
                self.set_pending({"type": "clarify", "kind": "remember",
                                  "deadline": None})

            elif memory_reply == MSG_ASK_FORGET:
                self.set_pending({"type": "clarify", "kind": "forget",
                                  "deadline": None})

            self.finish_local_reply(text, memory_reply)

            return

        # --- «Открой» без уточнения: задаём уточняющий вопрос ---

        if recognize_bare_verb(text):

            self.set_pending({"type": "clarify", "kind": "open",
                              "deadline": None})

            self.finish_local_reply(text, "Что именно открыть?")

            return

        # --- «Повтори» ---

        if REPEAT_RE.match(normalize_voice_text(text)):

            if self.last_action:

                self.run_actions(text, self.last_action)

            else:

                self.finish_local_reply(text, "Мне пока нечего повторять.")

            return

        # --- Быстрые действия без Qwen: одно или несколько подряд ---

        actions = split_sequence(text)

        if actions is None:

            single = recognize_action(text)

            if single is not None:
                actions = [single]

        if actions:

            self.run_actions(text, actions)

            return

        # --- Обычный разговор: Qwen ---

        self.start_llm(text)

    # ======================================
    # БЫСТРЫЕ ДЕЙСТВИЯ (ПРОГРАММЫ, САЙТЫ, МУЗЫКА, СИСТЕМА)
    # ======================================

    def run_actions(self, user_text, actions):

        quick = list(actions)

        power = None

        if quick and quick[-1][0] == "power":
            power = quick.pop()[1]

        self.last_action = list(actions)

        def job():

            results = []

            for index, action in enumerate(quick):

                results.append(execute_action(action))

                # Небольшая пауза, чтобы программа успела открыться
                if index < len(quick) - 1:
                    time.sleep(0.5)

            return results

        if not quick:

            self.on_actions_done(user_text, [], power)

            return

        self.start_task(
            job,
            lambda results: self.on_actions_done(user_text, results, power)
        )

    def on_actions_done(self, user_text, results, power):

        message = " ".join(result for result in results if result)

        if message:
            self.recent_actions.append(
                f"{datetime.now().strftime('%H:%M')} — {message}"
            )

        if power:

            info = POWER_ACTIONS[power]

            if info["confirm"]:

                # Важное действие: сначала спрашиваем подтверждение

                self.set_pending({
                    "type": "confirm",
                    "action": power,
                    "deadline": None
                })

                message = (message + " " if message else "") + info["ask"]

                self.finish_local_reply(user_text, message)

                return

            if message:
                self.finish_local_reply(user_text, message)

            self.execute_pending_power(power)

            return

        self.finish_local_reply(user_text, message or "Готово.")

    def execute_pending_power(self, action):

        self.start_task(
            lambda: run_power_action(action),
            self.on_power_done
        )

    def on_power_done(self, result):

        text, delayed = result

        if delayed:

            self.scheduled_power = True

            self.power_deadline = (
                time.monotonic() + POWER_DELAY_SECONDS + 5
            )

        self.say(text, save=True)

    def cancel_scheduled_power(self):

        self.start_task(abort_power_action, self.on_abort_done)

    def on_abort_done(self, ok):

        self.scheduled_power = False

        if ok:
            self.say("Выключение отменено.", save=True)
        else:
            self.say("Не получилось отменить: возможно, уже поздно.")

    def on_power_requested(self, action):

        # Qwen решил, что нужно важное действие (сигнал из AIWorker).
        # Само действие — только после слова «да».

        if self.active_request is None:
            return

        if action not in POWER_ACTIONS:
            return

        self.set_pending({
            "type": "confirm",
            "action": action,
            "deadline": None
        })

    # ======================================
    # ОТПРАВКА СООБЩЕНИЯ
    # ======================================

    def send_message(self):

        text = self.input.text().strip()

        if not text:
            return

        if self.is_busy():

            # Пока J.A.R.V.I.S. работает, можно только прервать его

            if parse_control_command(text) in ("stop", "cancel"):

                self.input.clear()

                self.handle_input(text)

            return

        self.input.clear()

        # Если микрофон включён, набранная команда тоже начинает диалог

        if self.mic_is_on() and self.mode != "active":
            self.set_mode("active")

        self.handle_input(text, voice=False)

    def start_llm(self, text):

        self.history.append({

            "role": "user",

            "content": text

        })

        self.history = trim_history(self.history)

        self.send_button.setDisabled(True)

        self.input.setDisabled(True)

        # Qwen получает актуальную память и контекст в системной подсказке

        self.apply_memory_to_prompt()

        self._request_seq += 1

        self.active_request = self._request_seq

        worker = AIWorker(
            self.history.copy(),
            self.active_request
        )

        worker.finished_answer.connect(
            self.receive_answer
        )

        worker.power_requested.connect(
            self.on_power_requested
        )

        self.worker = worker

        self.track_thread(worker)

        worker.start()

        self.refresh_status()

    # ======================================
    # ПОЛУЧЕНИЕ ОТВЕТА
    # ======================================

    def receive_answer(self, answer, history, request_id):

        # Ответ отменённого запроса выбрасываем

        if request_id != self.active_request:
            return

        self.active_request = None

        # Если Qwen запросил важное действие, но забыл спросить
        # подтверждение — спрашиваем сами

        if (
            self.pending
            and self.pending["type"] == "confirm"
            and "?" not in answer
        ):

            info = POWER_ACTIONS.get(self.pending["action"])

            if info:

                answer = answer.rstrip() + " " + info["ask"]

                if history and history[-1].get("role") == "assistant":
                    history[-1]["content"] = answer

        self.history = trim_history(history)

        self.add_message(
            "J.A.R.V.I.S.",
            answer
        )

        self.send_button.setDisabled(False)

        self.input.setDisabled(False)

        self.input.setFocus()

        self.worker = None

        self.speak(answer)

        self.refresh_status()

        self.update_deadlines()

    # ======================================
    # МИКРОФОН
    # ======================================

    def set_mic_button(self, active):

        if active:

            self.mic_button.setText("⏹️")

            self.mic_button.setStyleSheet(MIC_ACTIVE_STYLE)

        else:

            self.mic_button.setText("🎤")

            self.mic_button.setStyleSheet("")

    def auto_start_microphone(self):

        if not self.mic_is_on():
            self.toggle_microphone()

    def toggle_microphone(self):

        if self.speech_worker and self.speech_worker.isRunning():

            self.speech_worker.stop_listening()

            self.set_mic_button(False)

            self.set_mode("standby")

            self._status_override = ("ОСТАНОВКА МИКРОФОНА...", None)

            self.status.setText("ОСТАНОВКА МИКРОФОНА...")

            return

        model_path = (
            Path(__file__).resolve().parent
            / VOSK_MODEL_PATH
        )

        if not model_path.exists():

            self.flash_status("МОДЕЛЬ VOSK НЕ НАЙДЕНА")

            return

        self._status_override = None

        self.set_mode("active" if not WAKE_WORD_ENABLED else "standby")

        self.speech_worker = SpeechWorker()

        self.speech_worker.paused = self.tts.is_busy()

        self.speech_worker.recognized.connect(
            self.voice_recognized
        )

        self.speech_worker.partial.connect(
            self.voice_partial
        )

        self.speech_worker.stop_heard.connect(
            self.on_stop_heard
        )

        self.speech_worker.status_changed.connect(
            self.voice_status_changed
        )

        self.speech_worker.start()

        self.set_mic_button(True)

    def voice_status_changed(self, status):

        if status == "СЛУШАЮ ВАС...":

            self._status_override = None

            self.refresh_status()

        elif status == "SYSTEM ONLINE":

            self._status_override = None

            self.set_mic_button(False)

            self.set_mode("standby")

        else:

            self._status_override = (status, None)

            self.status.setText(status)

            self.hint_label.setText("")

        if (
            status.startswith("ОШИБКА")
            or status == "USB-МИКРОФОН НЕ НАЙДЕН"
        ):

            self.set_mic_button(False)

            self.mode = "standby"

            self.pending = None

    def voice_partial(self, text):

        self.show_heard(text, final=False)

    def on_stop_heard(self, word):

        # Услышали «стоп» / «отмена», пока J.A.R.V.I.S. говорил.
        # Если уже ничего не идёт — игнорируем (иначе «стоп»
        # поставил бы на паузу музыку).

        if not (self.is_busy() or self.is_speaking()):
            return

        words = normalize_voice_text(word).split()

        if any(item in CANCEL_WORDS for item in words):

            self.show_heard(word, final=True)

            self.handle_input("отмена", voice=True)

        else:

            self.show_heard(word, final=True)

            self.handle_input("стоп", voice=True)

    def voice_recognized(self, raw_text):

        raw_text = raw_text.strip()

        if not raw_text:
            return

        has_wake, rest = split_wake_word(raw_text)

        working = self.is_busy()

        control = parse_control_command(rest)

        # --- Спящий режим: слушаем только «проснись» ---

        if self.mode == "sleep":

            if control == "wake":

                self.show_heard(raw_text, final=True)

                self.handle_input(rest, voice=True)

            else:

                self.show_heard(raw_text, final=True, dim=True)

            return

        # --- Режим ожидания: нужно слово «Джарвис» ---

        if self.mode == "standby":

            if not has_wake:

                # Без обращения принимаем только «стоп / отмена»
                # (если что-то идёт) и «да / нет» (если ждём ответ)

                if (
                    (working or self.pending or self.scheduled_power)
                    and control in ("stop", "cancel")
                ):

                    self.show_heard(raw_text, final=True)

                    self.handle_input(rest, voice=True)

                    return

                if (
                    self.pending
                    and parse_yes_no(rest) in ("yes", "no")
                ):

                    self.show_heard(raw_text, final=True)

                    self.handle_input(rest, voice=True)

                    return

                self.show_heard(raw_text, final=True, dim=True)

                return

            # Услышали «Джарвис»: переходим в режим диалога

            self.set_mode("active")

            if not rest:

                self.show_heard(raw_text, final=True)

                self.speak("Слушаю.")

                self.refresh_status()

                return

        # --- Режим диалога: слово «Джарвис» не нужно ---

        self.show_heard(raw_text, final=True)

        if not rest:

            self.speak("Слушаю.")

            return

        if working:

            if control in ("stop", "cancel"):

                self.handle_input(rest, voice=True)

            else:

                # Запоминаем и выполним, когда закончу текущее дело

                self.input_queue.append(rest)

            return

        self.handle_input(rest, voice=True)

    # ======================================
    # ЧАТЫ: БОКОВАЯ ПАНЕЛЬ И СОХРАНЕНИЕ
    # ======================================

    def build_sidebar(self):

        sidebar = QFrame()

        sidebar.setObjectName("sidebar")

        sidebar.setFixedWidth(270)

        sidebar.setStyleSheet(
            "QFrame#sidebar {"
            " background-color: #0a121c;"
            " border-right: 1px solid #123b50;"
            "}"
        )

        box = QVBoxLayout(sidebar)

        box.setContentsMargins(14, 16, 14, 16)

        box.setSpacing(10)

        caption = QLabel("ЧАТЫ")

        caption.setFont(QFont("Arial", 10, QFont.Weight.Bold))

        box.addWidget(caption)

        new_button = QPushButton("+ Новый чат")

        new_button.clicked.connect(self.new_chat)

        box.addWidget(new_button)

        self.chat_search = QLineEdit()

        self.chat_search.setPlaceholderText("Поиск по чатам...")

        self.chat_search.setClearButtonEnabled(True)

        self.chat_search.textChanged.connect(
            lambda _text: self.search_timer.start()
        )

        box.addWidget(self.chat_search)

        self.chat_list = QListWidget()

        self.chat_list.itemClicked.connect(self.on_chat_item_clicked)

        box.addWidget(self.chat_list, 1)

        delete_button = QPushButton("🗑 Удалить чат")

        delete_button.setStyleSheet(
            "QPushButton { background-color: #263746; }"
            "QPushButton:hover { background-color: #8a2b3a; }"
        )

        delete_button.clicked.connect(self.delete_selected_chat)

        box.addWidget(delete_button)

        memory_button = QPushButton("🧠 Память")

        memory_button.clicked.connect(self.open_memory_dialog)

        box.addWidget(memory_button)

        return sidebar

    def toggle_sidebar(self):

        self.sidebar.setVisible(not self.sidebar.isVisible())

    def is_busy(self):

        # Qwen думает или выполняется фоновая команда

        return (
            (self.worker is not None and self.worker.isRunning())
            or bool(self._tasks)
        )

    def new_history(self):

        return [
            {
                "role": "system",
                "content": SYSTEM_PROMPT
            }
        ]

    def start_storage(self):

        # Читаем память и чаты из базы в фоновом потоке

        self.db.call(db_startup, self.on_storage_loaded)

    def on_storage_loaded(self, data):

        self.memory = data["facts"]

        self.show_chat_list(data["chats"])

        # Восстанавливаем последний чат, если пользователь
        # ещё не успел начать новый

        if self.current_chat_id is None and data["last_id"]:

            self.restore_chat(data["last_id"], data["messages"])

        else:

            self.apply_memory_to_prompt()

    def on_db_failed(self, error):

        if self._db_error_shown:
            return

        self._db_error_shown = True

        self.add_message(
            "СИСТЕМА",
            f"Ошибка базы данных: {error}. "
            "История и память могут не сохраняться.",
            save=False
        )

    def ensure_chat(self, first_text):

        if self.current_chat_id is not None:
            return

        chat_id = uuid.uuid4().hex

        self.current_chat_id = chat_id

        title = make_chat_title(first_text)

        self.db.call(
            lambda chat, mem: db_create_chat(chat, chat_id, title)
        )

    def save_message(self, author, message):

        if self.current_chat_id is None:
            return

        chat_id = self.current_chat_id

        role = AUTHOR_TO_ROLE.get(author, "system")

        content = str(message)

        self.db.call(
            lambda chat, mem: db_save_message(chat, chat_id, role, content)
        )

    def refresh_chat_list(self):

        query = self.chat_search.text().strip()

        self.db.call(
            lambda chat, mem: db_list_chats(chat, query),
            self.show_chat_list
        )

    def show_chat_list(self, chats):

        self.chat_list.clear()

        for chat in chats:

            item = QListWidgetItem(chat["title"])

            item.setData(Qt.ItemDataRole.UserRole, chat["id"])

            item.setToolTip(chat["title"])

            self.chat_list.addItem(item)

        self.highlight_current_chat()

    def highlight_current_chat(self):

        self.chat_list.clearSelection()

        self.chat_list.setCurrentRow(-1)

        if self.current_chat_id is None:
            return

        for row in range(self.chat_list.count()):

            item = self.chat_list.item(row)

            if item.data(Qt.ItemDataRole.UserRole) == self.current_chat_id:

                self.chat_list.setCurrentItem(item)

                break

    def restore_chat(self, chat_id, rows):

        self.current_chat_id = chat_id

        self.history = self.new_history()

        self.chat.clear()

        for role, content in rows:

            self.add_message(
                ROLE_TO_AUTHOR.get(role, "СИСТЕМА"),
                content,
                save=False
            )

            if role in ("user", "assistant"):

                self.history.append({
                    "role": role,
                    "content": content
                })

        self.history = trim_history(self.history)

        self.apply_memory_to_prompt()

        self.highlight_current_chat()

    def reset_to_empty_chat(self):

        self.current_chat_id = None

        self._pending_chat_id = None

        self.history = self.new_history()

        self.apply_memory_to_prompt()

        self.chat.clear()

        self.add_message(
            "J.A.R.V.I.S.",
            "Новый чат открыт. К вашим услугам.",
            save=False
        )

        self.highlight_current_chat()

    def new_chat(self):

        if self.is_busy():

            self.flash_status("ПОДОЖДИТЕ, J.A.R.V.I.S. ЕЩЁ ОТВЕЧАЕТ")

            return

        self.stop_speaking()

        # Старый чат уже сохранён: сообщения пишутся в базу сразу

        self.reset_to_empty_chat()

        self.input.setFocus()

    def on_chat_item_clicked(self, item):

        self.open_chat(item.data(Qt.ItemDataRole.UserRole))

    def open_chat(self, chat_id):

        if chat_id == self.current_chat_id:
            return

        if self.is_busy():

            self.flash_status("ПОДОЖДИТЕ, J.A.R.V.I.S. ЕЩЁ ОТВЕЧАЕТ")

            self.highlight_current_chat()

            return

        self.stop_speaking()

        self._pending_chat_id = chat_id

        self.db.call(
            lambda chat, mem: db_load_messages(chat, chat_id),
            lambda rows: self.on_chat_loaded(chat_id, rows)
        )

    def on_chat_loaded(self, chat_id, rows):

        # Если пользователь уже кликнул по другому чату — игнорируем

        if self._pending_chat_id != chat_id:
            return

        self._pending_chat_id = None

        if self.is_busy():
            return

        self.restore_chat(chat_id, rows)

        self.input.setFocus()

    def delete_selected_chat(self):

        item = self.chat_list.currentItem()

        if item is None:

            self.flash_status("ВЫБЕРИТЕ ЧАТ В СПИСКЕ")

            return

        chat_id = item.data(Qt.ItemDataRole.UserRole)

        title = item.text()

        if chat_id == self.current_chat_id and self.is_busy():

            self.flash_status("ПОДОЖДИТЕ, J.A.R.V.I.S. ЕЩЁ ОТВЕЧАЕТ")

            return

        answer = QMessageBox.question(
            self,
            "Удалить чат",
            f"Удалить чат «{title}»?\nЭто действие нельзя отменить.",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )

        if answer != QMessageBox.StandardButton.Yes:
            return

        self.db.call(
            lambda chat, mem: db_delete_chat(chat, chat_id)
        )

        if chat_id == self.current_chat_id:

            self.stop_speaking()

            self.reset_to_empty_chat()

        self.refresh_chat_list()

    # ======================================
    # ПОСТОЯННАЯ ПАМЯТЬ
    # ======================================

    def apply_memory_to_prompt(self):

        prompt = SYSTEM_PROMPT

        if self.memory:

            lines = "\n".join(
                f"- {fact['text']}" for fact in self.memory
            )

            prompt += (
                "\n\nПОСТОЯННАЯ ПАМЯТЬ О ПОЛЬЗОВАТЕЛЕ.\n"
                "Это факты, которые пользователь сам рассказал и просил "
                "запомнить (слово «я» в них означает самого пользователя):\n"
                + lines +
                "\nИспользуй эти сведения, когда они уместны в разговоре. "
                "Не перечисляй их без просьбы."
            )

        # Текущий контекст: дата, время и недавние действия помощника.
        # Помогает понимать «сделай это снова», «закрой то, что открыл».

        prompt += (
            "\n\nТЕКУЩИЙ КОНТЕКСТ.\n"
            f"Сейчас: {datetime.now().strftime('%d.%m.%Y, %H:%M')}."
        )

        if self.recent_actions:

            prompt += (
                "\nНедавно ты выполнил: "
                + "; ".join(self.recent_actions)
                + "."
            )

        if self.history and self.history[0].get("role") == "system":

            self.history[0] = {
                "role": "system",
                "content": prompt
            }

        else:

            self.history.insert(0, {
                "role": "system",
                "content": prompt
            })

    def finish_local_reply(self, user_text, reply):

        # Ответ без Qwen (память, быстрые команды): показать,
        # запомнить в истории, озвучить

        if not reply:
            reply = "Готово."

        self.add_message("J.A.R.V.I.S.", reply)

        self.history.append({
            "role": "user",
            "content": user_text
        })

        self.history.append({
            "role": "assistant",
            "content": reply
        })

        self.history = trim_history(self.history)

        self.speak(reply)

        self.refresh_status()

        self.update_deadlines()

    def memory_add_fact(self, text, category=None, key=""):

        fact = {
            "id": uuid.uuid4().hex,
            "category": category or guess_category(text),
            "key": key,
            "text": text
        }

        self.memory.append(fact)

        snapshot = dict(fact)

        stamp = now_iso()

        self.db.call(
            lambda chat, mem: db_add_fact(mem, snapshot, stamp)
        )

        self.apply_memory_to_prompt()

        return fact

    def memory_update_fact(self, fact_id, text):

        for fact in self.memory:

            if fact["id"] == fact_id:

                fact["text"] = text

                if fact.get("key") != "name":
                    fact["category"] = guess_category(text)

                category = fact["category"]

                self.db.call(
                    lambda chat, mem: db_update_fact(
                        mem, fact_id, text, category
                    )
                )

                break

        self.apply_memory_to_prompt()

    def memory_delete_fact(self, fact_id):

        self.memory = [
            fact for fact in self.memory if fact["id"] != fact_id
        ]

        self.db.call(
            lambda chat, mem: db_delete_fact(mem, fact_id)
        )

        self.apply_memory_to_prompt()

    def memory_clear(self):

        self.memory = []

        self.db.call(
            lambda chat, mem: db_clear_facts(mem)
        )

        self.apply_memory_to_prompt()

    def memory_name(self):

        for fact in self.memory:

            if fact.get("key") == "name":

                text = fact["text"]

                if text.startswith(NAME_PREFIX):
                    return text[len(NAME_PREFIX):]

                return text

        return None

    def memory_set_name(self, name):

        text = NAME_PREFIX + name

        for fact in self.memory:

            if fact.get("key") == "name":

                if fact["text"] == text:

                    return f"Да, я помню. Тебя зовут {name}."

                self.memory_update_fact(fact["id"], text)

                return f"Хорошо, теперь буду звать тебя {name}."

        self.memory_add_fact(text, category="имя", key="name")

        return f"Приятно познакомиться, {name}."

    def memory_remember(self, fact_text):

        cleaned = clean_for_match(fact_text)

        name_match = re.search(NAME_SET_PATTERN, cleaned)

        if (
            name_match
            and len(cleaned.split()) <= 4
            and name_match.group(1) not in NAME_STOPWORDS
        ):

            return self.memory_set_name(format_name(name_match.group(1)))

        for fact in self.memory:

            if clean_for_match(fact["text"]) == cleaned:

                return "Я уже это помню."

        self.memory_add_fact(fact_text)

        return "Запомнил."

    def memory_forget(self, target):

        target_clean = clean_for_match(target)

        if re.fullmatch(
            r"(?:все|всю память|память|все обо мне|"
            r"все что (?:ты )?(?:обо мне )?(?:знаешь|помнишь|запомнил))",
            target_clean
        ):

            return (
                "Чтобы стереть всю память, откройте окно «Память» "
                "и нажмите «Очистить всё»."
            )

        found = find_facts_to_forget(self.memory, target)

        if not found:

            return "Я не нашёл такого в памяти."

        for fact in found:

            self.memory_delete_fact(fact["id"])

        if len(found) == 1:

            return "Хорошо, забыл."

        return f"Хорошо, забыл записей: {len(found)}."

    def memory_recall(self):

        if not self.memory:

            return "Пока я ничего о тебе не запомнил."

        lines = "\n".join(f"• {fact['text']}" for fact in self.memory)

        return "Вот что я помню:\n" + lines

    def handle_memory_command(self, text):

        # Возвращает ответ, если это команда памяти, иначе None

        cleaned = clean_for_match(text)

        if not cleaned:
            return None

        match = REMEMBER_RE.match(text)

        if match:

            fact_text = match.group(1).strip(" \t\r\n.,;:!?-")

            if not fact_text:
                return MSG_ASK_REMEMBER

            return self.memory_remember(fact_text)

        match = FORGET_RE.match(text)

        if match:

            target = match.group(1).strip(" \t\r\n.,;:!?-")

            if not target:
                return MSG_ASK_FORGET

            return self.memory_forget(target)

        if any(re.search(pattern, cleaned) for pattern in RECALL_PATTERNS):

            return self.memory_recall()

        if re.search(NAME_ASK_PATTERN, cleaned):

            name = self.memory_name()

            if name:
                return f"Тебя зовут {name}."

            return (
                "Я пока не знаю, как тебя зовут. "
                "Скажи: меня зовут, и своё имя."
            )

        if len(cleaned.split()) <= 6:

            match = re.search(NAME_SET_PATTERN, cleaned)

            if match and match.group(1) not in NAME_STOPWORDS:

                return self.memory_set_name(format_name(match.group(1)))

        return None

    def open_memory_dialog(self):

        dialog = MemoryDialog(self)

        dialog.exec()

        self.input.setFocus()

    # ======================================
    # ЗАКРЫТИЕ ПРОГРАММЫ
    # ======================================

    def closeEvent(self, event):

        self.tick_timer.stop()

        self.tts.shutdown()

        self.stats_worker.stop()

        if self.speech_worker and self.speech_worker.isRunning():

            self.speech_worker.stop_listening()

            self.speech_worker.wait(2000)

        if self.worker and self.worker.isRunning():

            self.worker.cancel()

            self.worker.wait(2000)

        for thread in list(self._threads):

            if thread.isRunning():
                thread.wait(1500)

        self.stats_worker.wait(3000)

        self.tts.wait(2000)

        # Дожидаемся записи в базы и закрываем их

        self.db.close()

        event.accept()


# ==========================================
# ЗАПУСК
# ==========================================

if __name__ == "__main__":

    app = QApplication(sys.argv)

    window = Jarvis()

    window.show()

    sys.exit(app.exec())
