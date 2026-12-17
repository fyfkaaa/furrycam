#!/usr/bin/env python3
"""FurryCam для Windows: веб-камера с фурри на customtkinter.

Кадры рисуются в 640x480 при 30 fps, показываются в окне и могут
отдаваться в виртуальную камеру (OBS Virtual Camera или Unity Capture)
через pyvirtualcam. Виртуальный микрофон FurryMic работает через
VB-Audio Virtual Cable и sounddevice.

Зависимости Windows:
    pip install customtkinter pillow pyvirtualcam numpy sounddevice
"""

from __future__ import annotations

import ctypes
import importlib
import json
import math
import os
import queue
import random
import shutil
import site
import subprocess
import sys
import tempfile
import threading
import time
import webbrowser
from dataclasses import asdict, dataclass
from datetime import datetime
from pathlib import Path
from typing import Optional

import customtkinter as ctk
from PIL import Image, ImageDraw, ImageFilter, ImageOps
from tkinter import colorchooser, filedialog, messagebox

try:
    import numpy as np
except Exception:
    np = None
try:
    import pyvirtualcam
except Exception:
    pyvirtualcam = None

if sys.platform == "win32":
    import winsound
else:
    winsound = None

APP_DIR = Path(__file__).resolve().parent
if sys.platform == "win32":
    _APPDATA = Path(os.environ.get("APPDATA") or (Path.home() / "AppData" / "Roaming"))
    _LOCALAPPDATA = Path(os.environ.get("LOCALAPPDATA") or (Path.home() / "AppData" / "Local"))
    CONFIG_PATH = _APPDATA / "furrycam" / "settings.json"
    CACHE_DIR = _LOCALAPPDATA / "furrycam"
else:
    # Запасной путь, чтобы файл можно было запустить и проверить вне Windows.
    CONFIG_PATH = Path.home() / ".config" / "furrycam" / "settings.json"
    CACHE_DIR = Path.home() / ".cache" / "furrycam"

SNAPSHOT_DIR = APP_DIR / "snapshots"
MEOW_FILE = APP_DIR / "boykisser-meow.mp3"
MEOW_CACHE = CACHE_DIR / "meow.wav"
# Два «мяу» в boykisser-meow.mp3, секунды от начала файла.
MEOW_WINDOWS = ((0.72, 1.30), (1.80, 2.38))
MEOW_DURATION_MS = 2500

# Виртуальный микрофон: PCM s16le 44.1 kHz стерео уходит в VB-Audio Virtual Cable.
SAMPLE_RATE = 44100
CHANNELS = 2
CHUNK_FRAMES = 882  # 20 мс
CHUNK_BYTES = CHUNK_FRAMES * CHANNELS * 2
CHUNK_SECONDS = CHUNK_FRAMES / SAMPLE_RATE
MIC_LABEL = "FurryMic"
MEOW_RAW_CACHE = CACHE_DIR / "meow.raw"

WIDTH, HEIGHT, FPS = 640, 480, 30
PREVIEW_MS = 83

BG = "#141210"
PANEL = "#1d1a17"
CARD = "#25211d"
CARD_HOVER = "#2d2823"
CARD_ACTIVE = "#342d27"
LINE = "#38312b"
TEXT = "#f3eee7"
MUTED = "#a79e93"
ACCENT = "#e35d52"
ACCENT_HOVER = "#ef6f64"
GOOD = "#58c98a"
WARN = "#e0b050"

VB_CABLE_URL = "https://vb-audio.com/Cable/"
UNITY_CAPTURE_URL = "https://github.com/schellingb/UnityCapture"
OBS_DOWNLOAD_URL = "https://obsproject.com/download"


@dataclass(frozen=True)
class Variant:
    key: str
    label: str
    filename: str
    fit: float


@dataclass(frozen=True)
class Backdrop:
    key: str
    label: str
    color: tuple[int, int, int]


VARIANTS = (
    Variant("base", "Базовая", "furry base.jpeg", 0.78),
    Variant("mouth", "Рот открыт", "furry mouth open.jpeg", 0.70),
    Variant("big", "Огромная", "furry bolshoi.jpeg", 0.86),
)
VARIANT_BY_KEY = {v.key: v for v in VARIANTS}

BACKDROPS = (
    Backdrop("studio", "Студия", (24, 22, 20)),
    Backdrop("paper", "Бумага", (240, 234, 224)),
    Backdrop("green", "Хромакей", (0, 177, 64)),
    Backdrop("custom", "Свой", (24, 22, 20)),
)
BACKDROP_BY_KEY = {b.key: b for b in BACKDROPS}
BG_BY_LABEL = {b.label: b.key for b in BACKDROPS}

DEFAULT_CUSTOM_BG = "#1a1816"

CAMERA_BACKENDS = (
    ("obs", "OBS Virtual Camera"),
    ("unitycapture", "Unity Capture"),
)
CAMERA_LABEL_BY_KEY = {key: label for key, label in CAMERA_BACKENDS}
CAMERA_KEY_BY_LABEL = {label: key for key, label in CAMERA_BACKENDS}


def _hex_to_rgb(value: str, fallback: tuple[int, int, int]) -> tuple[int, int, int]:
    text = (value or "").strip().lstrip("#")
    if len(text) == 3:
        text = "".join(ch * 2 for ch in text)
    if len(text) != 6:
        return fallback
    try:
        return int(text[0:2], 16), int(text[2:4], 16), int(text[4:6], 16)
    except ValueError:
        return fallback


@dataclass
class Settings:
    variant: str = "base"
    size: float = 1.0
    mirror: bool = False
    background: str = "studio"
    background_custom: str = DEFAULT_CUSTOM_BG
    background_image: str = ""
    mimic: bool = True
    breathe: bool = True
    device: str = ""


# --------------------------------------------------------------------------- #
# Картинки
# --------------------------------------------------------------------------- #


def _clean_white(img: Image.Image) -> Image.Image:
    return img.point(lambda v: 255 if v > 240 else v)


def _cutout(src: Image.Image) -> Image.Image:
    """Вырезает белый фон, оставляя белые участки внутри контура."""
    w, h = src.size
    gray = src.convert("L")
    dark = gray.point(lambda v: 255 if v < 232 else 0).filter(ImageFilter.MaxFilter(3))
    content = dark.getbbox()
    if not content:
        return src.convert("RGBA")

    # Точка внутри персонажа: ближайший белый пиксель к центру кадра.
    tx, ty = w // 2, h // 2
    for radius in range(0, 60):
        found = None
        for dy in range(-radius, radius + 1):
            for dx in range(-radius, radius + 1):
                x, y = tx + dx, ty + dy
                if 0 <= x < w and 0 <= y < h and dark.getpixel((x, y)) == 0:
                    found = (x, y)
                    break
            if found:
                break
        if found:
            tx, ty = found
            break

    def fill(barrier_y: int) -> Image.Image:
        # Горизонтальная перемычка замыкает открытый снизу контур (шею, лапы).
        mask = dark.copy()
        ImageDraw.Draw(mask).line([(0, barrier_y), (w - 1, barrier_y)], fill=255, width=3)
        for x in range(w):
            if mask.getpixel((x, 0)) == 0:
                ImageDraw.floodfill(mask, (x, 0), 128)
        for y in range(h):
            for x in (0, w - 1):
                if mask.getpixel((x, y)) == 0:
                    ImageDraw.floodfill(mask, (x, y), 128)
        return mask

    lo, hi = content[1], content[3] - 1
    a, b = lo, hi
    while a < b:
        mid = (a + b + 1) // 2
        if fill(mid).getpixel((tx, ty)) != 128:
            a = mid
        else:
            b = mid - 1
    barrier_y = a

    mask = fill(barrier_y)
    alpha = mask.point(lambda v: 0 if v == 128 else 255)
    ImageDraw.Draw(alpha).rectangle([0, barrier_y, w, h], fill=0)
    alpha = alpha.filter(ImageFilter.MinFilter(3)).filter(ImageFilter.GaussianBlur(0.5))

    out = src.copy()
    out.putalpha(alpha)
    box = out.getbbox()
    return out.crop(box) if box else out


def load_assets() -> dict[str, Image.Image]:
    missing = [v.filename for v in VARIANTS if not (APP_DIR / v.filename).exists()]
    if missing:
        raise FileNotFoundError("\n".join(missing))
    assets: dict[str, Image.Image] = {}
    for v in VARIANTS:
        src = Image.open(APP_DIR / v.filename).convert("RGB")
        assets[v.key] = _cutout(_clean_white(src))
    return assets


# --------------------------------------------------------------------------- #
# Системные помощники Windows
# --------------------------------------------------------------------------- #


def _subprocess_flags() -> int:
    if sys.platform == "win32":
        return int(getattr(subprocess, "CREATE_NO_WINDOW", 0))
    return 0


def _import_deps() -> None:
    """Пробует импортировать необязательные пакеты (в т.ч. после pip install)."""
    global np, pyvirtualcam
    importlib.invalidate_caches()
    try:
        user_site = site.getusersitepackages()
        if user_site and os.path.isdir(user_site) and user_site not in sys.path:
            site.addsitedir(user_site)
    except Exception:
        pass
    try:
        import numpy as _np
        np = _np
    except Exception:
        np = None
    try:
        import pyvirtualcam as _pvc
        pyvirtualcam = _pvc
    except Exception:
        pyvirtualcam = None


def _pyvirtualcam_available() -> bool:
    _import_deps()
    return pyvirtualcam is not None and np is not None


def _find_ffmpeg() -> Optional[str]:
    found = shutil.which("ffmpeg")
    if found:
        return found
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None


def _obs_installed() -> bool:
    if sys.platform != "win32":
        return False
    try:
        import winreg
        key = winreg.OpenKey(
            winreg.HKEY_CLASSES_ROOT,
            r"CLSID\{A3FCE0F5-3493-419F-958A-ABA1250EC20B}",
        )
        winreg.CloseKey(key)
        return True
    except Exception:
        pass
    pf = Path(os.environ.get("ProgramFiles", r"C:\Program Files"))
    dll = pf / "obs-studio" / "data" / "obs-plugins" / "win-dshow" / "obs-virtualcam-module64.dll"
    return dll.exists()


def _unitycapture_installed() -> bool:
    if sys.platform != "win32":
        return False
    roots = [
        Path(os.environ.get("ProgramFiles", r"C:\Program Files")),
        Path(os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)")),
        Path(os.environ.get("WINDIR", r"C:\Windows")) / "System32",
    ]
    names = ("UnityCaptureFilter64.dll", "UnityCaptureFilter32.dll")
    for root in roots:
        for folder in (root, root / "UnityCapture"):
            for name in names:
                if (folder / name).exists():
                    return True
    return False


def available_cameras() -> list[tuple[str, str]]:
    if not _pyvirtualcam_available():
        return []
    found: list[tuple[str, str]] = []
    if _obs_installed():
        found.append(("obs", CAMERA_LABEL_BY_KEY["obs"]))
    if _unitycapture_installed():
        found.append(("unitycapture", CAMERA_LABEL_BY_KEY["unitycapture"]))
    return found


def virtual_mic_devices() -> list[tuple[int, str]]:
    """Устройства воспроизведения VB-Audio Virtual Cable / VoiceMeeter."""
    try:
        import sounddevice as sd
    except Exception:
        return []
    try:
        devices = sd.query_devices()
    except Exception:
        return []
    found: list[tuple[int, str]] = []
    markers = ("cable input", "voicemeeter input", "voicemeeter aux input", "virtual cable", "furrymic")
    for idx, dev in enumerate(devices):
        try:
            if int(dev.get("max_output_channels", 0)) < CHANNELS:
                continue
            name = str(dev.get("name", ""))
        except Exception:
            continue
        low = name.lower()
        if any(marker in low for marker in markers):
            found.append((idx, name))
    return found


def _is_temp_path(path: Path) -> bool:
    try:
        resolved = str(path.resolve()).lower()
    except OSError:
        resolved = str(path).lower()
    temp = str(Path(tempfile.gettempdir()).resolve()).lower().rstrip("\\/")
    if temp and resolved.startswith(temp):
        return True
    return resolved.startswith("/tmp") or resolved.startswith("/run/user")


# --------------------------------------------------------------------------- #
# Звук: «мяу» и виртуальный микрофон
# --------------------------------------------------------------------------- #


def _decode_meow_pcm() -> bytes:
    """PCM s16le 44.1 kHz стерео из boykisser-meow.mp3 (с кэшем)."""
    if not MEOW_FILE.exists():
        return b""
    try:
        if MEOW_RAW_CACHE.exists() and MEOW_RAW_CACHE.stat().st_mtime >= MEOW_FILE.stat().st_mtime:
            cached = MEOW_RAW_CACHE.read_bytes()
            if cached:
                return cached
        ffmpeg = _find_ffmpeg()
        if not ffmpeg:
            return b""
        res = subprocess.run(
            [
                ffmpeg, "-v", "error", "-i", str(MEOW_FILE),
                "-f", "s16le", "-acodec", "pcm_s16le",
                "-ar", str(SAMPLE_RATE), "-ac", str(CHANNELS), "-",
            ],
            capture_output=True, timeout=20, creationflags=_subprocess_flags(),
        )
        if res.returncode != 0 or not res.stdout:
            return b""
        MEOW_RAW_CACHE.parent.mkdir(parents=True, exist_ok=True)
        MEOW_RAW_CACHE.write_bytes(res.stdout)
        return res.stdout
    except (OSError, subprocess.SubprocessError):
        return b""


class VirtualMic:
    """Виртуальный микрофон FurryMic поверх VB-Audio Virtual Cable."""

    def __init__(self) -> None:
        self.device_index: Optional[int] = None
        self.device_name: Optional[str] = None
        self._thread: Optional[threading.Thread] = None
        self._stop = threading.Event()
        self._pcm = b""
        self._pos = 0
        self._lock = threading.Lock()
        self._active = False
        self._error: Optional[str] = None

    @property
    def running(self) -> bool:
        return self._active and self._error is None

    def problem(self) -> Optional[str]:
        return self._error

    def start(self, device_index: Optional[int] = None) -> None:
        if self.running:
            return
        try:
            import sounddevice as sd
        except Exception:
            raise RuntimeError(
                "Не установлен sounddevice. Выполни в терминале:\n\npip install sounddevice"
            )
        pcm = _decode_meow_pcm()
        if not pcm:
            raise RuntimeError(
                "Не удалось декодировать boykisser-meow.mp3.\n\n"
                "Нужен ffmpeg (например: winget install Gyan.FFmpeg) и файл звука рядом с swindows.py."
            )
        devices = virtual_mic_devices()
        if not devices:
            raise RuntimeError(
                "Не найден виртуальный аудиокабель.\n\n"
                "Установи VB-Audio Virtual Cable:\n"
                f"{VB_CABLE_URL}\n\n"
                "После установки перезагрузи компьютер и включи микрофон снова."
            )
        pick = None
        if device_index is not None:
            pick = next((d for d in devices if d[0] == device_index), None)
        if pick is None:
            pick = devices[0]
        self.device_index, self.device_name = pick

        self._pcm = pcm
        self._error = None
        with self._lock:
            self._pos = len(pcm)
        self._stop.clear()
        self._active = True
        self._thread = threading.Thread(target=self._run, args=(sd,), daemon=True, name="furry-mic")
        self._thread.start()

    def stop(self) -> None:
        self._active = False
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=1.5)
            self._thread = None

    def trigger(self) -> None:
        if not self.running:
            return
        with self._lock:
            self._pos = 0

    def _callback(self, outdata, frames, time_info, status) -> None:
        size = frames * CHANNELS * 2
        with self._lock:
            if self._pcm and self._pos < len(self._pcm):
                piece = self._pcm[self._pos:self._pos + size]
                self._pos += len(piece)
            else:
                piece = b""
        if len(piece) < size:
            piece += bytes(size - len(piece))
        outdata[:] = piece

    def _run(self, sd) -> None:
        try:
            stream = sd.RawOutputStream(
                samplerate=SAMPLE_RATE,
                blocksize=CHUNK_FRAMES,
                device=self.device_index,
                channels=CHANNELS,
                dtype="int16",
                callback=self._callback,
            )
            with stream:
                while not self._stop.is_set():
                    self._stop.wait(0.2)
        except Exception as exc:
            if not self._stop.is_set():
                self._error = str(exc).strip() or exc.__class__.__name__
            self._active = False


def _mci_send(command: str) -> int:
    if sys.platform != "win32":
        return 1
    try:
        return int(ctypes.windll.winmm.mciSendStringW(command, None, 0, None))
    except Exception:
        return 1


def _mci_error_text(code: int) -> str:
    if sys.platform != "win32":
        return f"код MCI {code}"
    buf = ctypes.create_unicode_buffer(256)
    try:
        ctypes.windll.winmm.mciGetErrorStringW(code, buf, len(buf))
        return buf.value or f"код MCI {code}"
    except Exception:
        return f"код MCI {code}"


class _MciPlayback:
    """Асинхронное воспроизведение mp3/wav через MCI (без окна и консоли)."""

    def __init__(self, path: Path):
        self.alias = f"furrycam_{id(self)}"
        self._closed = False
        code = _mci_send(f'open "{path}" type mpegvideo alias {self.alias}')
        if code != 0:
            raise OSError(_mci_error_text(code))
        code = _mci_send(f"play {self.alias} from 0")
        if code != 0:
            err = _mci_error_text(code)
            self._close_mci()
            raise OSError(err)

    def _close_mci(self) -> None:
        if not self._closed:
            self._closed = True
            _mci_send(f"stop {self.alias}")
            _mci_send(f"close {self.alias}")

    def poll(self) -> Optional[int]:
        if self._closed or sys.platform != "win32":
            return 0
        buf = ctypes.create_unicode_buffer(32)
        try:
            code = ctypes.windll.winmm.mciSendStringW(
                f"status {self.alias} mode", buf, len(buf), None,
            )
        except Exception:
            return 0
        if code != 0:
            return 0
        return None if buf.value.strip().lower() == "playing" else 0

    def terminate(self) -> None:
        self._close_mci()


class _WinsoundPlayback:
    def __init__(self, path: Path):
        winsound.PlaySound(
            str(path),
            winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT,
        )

    def poll(self) -> Optional[int]:
        return None

    def terminate(self) -> None:
        try:
            winsound.PlaySound(None, 0)
        except Exception:
            pass


def _prepare_meow_wav() -> Optional[Path]:
    """Декодирует mp3 в wav для мгновенного старта; None, если не вышло."""
    if not MEOW_FILE.exists():
        return None
    try:
        if MEOW_CACHE.exists() and MEOW_CACHE.stat().st_mtime >= MEOW_FILE.stat().st_mtime:
            return MEOW_CACHE
        ffmpeg = _find_ffmpeg()
        if not ffmpeg:
            return None
        MEOW_CACHE.parent.mkdir(parents=True, exist_ok=True)
        tmp = MEOW_CACHE.with_suffix(".tmp.wav")
        subprocess.run(
            [ffmpeg, "-v", "error", "-y", "-i", str(MEOW_FILE), "-ar", "44100", "-ac", "2", str(tmp)],
            check=True, timeout=20, capture_output=True, creationflags=_subprocess_flags(),
        )
        tmp.replace(MEOW_CACHE)
        return MEOW_CACHE
    except (OSError, subprocess.SubprocessError):
        return None


def _play_meow_audio(wav: Optional[Path]):
    if sys.platform == "win32":
        if wav is not None and wav.exists():
            try:
                return _WinsoundPlayback(wav)
            except Exception:
                pass
        try:
            return _MciPlayback(MEOW_FILE)
        except Exception:
            return None
    if not MEOW_FILE.exists():
        return None
    candidates = [
        ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet", str(MEOW_FILE)],
        ["mpv", "--no-video", "--really-quiet", "--no-terminal", str(MEOW_FILE)],
    ]
    for cmd in candidates:
        if not shutil.which(cmd[0]):
            continue
        try:
            return subprocess.Popen(
                cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
        except OSError:
            continue
    return None


# --------------------------------------------------------------------------- #
# Движок камеры
# --------------------------------------------------------------------------- #


class _Stream:
    def __init__(self, cam, backend: str, label: str):
        self.cam = cam
        self.backend = backend
        self.label = label
        self.queue: queue.Queue = queue.Queue(maxsize=3)
        self.stop = threading.Event()
        self.error: Optional[str] = None
        self.thread: Optional[threading.Thread] = None


class FurryCamera:
    def __init__(self, assets: dict[str, Image.Image], settings: Settings):
        self.assets = assets
        self.settings = settings
        self._lock = threading.Lock()
        self._latest: Optional[Image.Image] = None
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self._stream: Optional[_Stream] = None
        self._scale_cache: dict[tuple, Image.Image] = {}
        self._last_variant: Optional[str] = None
        self._mouth = False
        self._next_switch = 0.0
        self._meow_start: Optional[float] = None
        self._bg_cache_key: Optional[tuple] = None
        self._bg_cache_img: Optional[Image.Image] = None

    # --- жизненный цикл ---

    def start(self) -> None:
        if self._thread is not None:
            return
        self._thread = threading.Thread(target=self._render_loop, daemon=True, name="furry-render")
        self._thread.start()

    def shutdown(self) -> None:
        self._stop.set()
        self.stop_virtual()
        if self._thread is not None:
            self._thread.join(timeout=1.0)

    def latest(self) -> Optional[Image.Image]:
        return self._latest

    def trigger_meow(self) -> None:
        self._meow_start = time.monotonic()

    def is_meowing_at(self, now: float) -> bool:
        if self._meow_start is None:
            return False
        t = now - self._meow_start
        if t > MEOW_WINDOWS[-1][1] + 0.05:
            self._meow_start = None
            return False
        return any(start <= t <= end for start, end in MEOW_WINDOWS)

    # --- кадр ---

    def compose(self, now: float) -> Image.Image:
        s = self.settings
        key = s.variant if s.variant in self.assets else "base"

        if self.is_meowing_at(now):
            key = "mouth"
        elif key in ("base", "mouth"):
            if key != self._last_variant:
                self._mouth = key == "mouth"
                self._next_switch = now + random.uniform(2.4, 4.4)
            elif s.mimic and now >= self._next_switch:
                self._mouth = not self._mouth
                self._next_switch = now + random.uniform(2.4, 4.4)
            if s.mimic:
                key = "mouth" if self._mouth else "base"
        self._last_variant = s.variant

        frame = self._background_frame()

        squash = 1.0
        if s.breathe:
            squash = 1.0 + 0.007 * math.sin(now * 2 * math.pi * 0.3)
        sprite = self._scaled_sprite(key, float(s.size), bool(s.mirror), squash)

        x = (WIDTH - sprite.width) // 2
        y = HEIGHT - sprite.height + 2
        frame.paste(sprite, (x, y), sprite)
        return frame

    def _background_frame(self) -> Image.Image:
        s = self.settings
        key = s.background if s.background in BACKDROP_BY_KEY else "studio"
        if key != "custom":
            return Image.new("RGB", (WIDTH, HEIGHT), BACKDROP_BY_KEY[key].color)

        path = (s.background_image or "").strip()
        color = s.background_custom or DEFAULT_CUSTOM_BG
        stamp = None
        if path:
            try:
                st = os.stat(path)
                stamp = (path, st.st_mtime_ns, st.st_size)
            except OSError:
                stamp = (path, None, None)
        cache_key = (stamp, color)
        if cache_key == self._bg_cache_key and self._bg_cache_img is not None:
            return self._bg_cache_img.copy()

        base: Optional[Image.Image] = None
        if stamp is not None and stamp[1] is not None:
            try:
                with Image.open(path) as src:
                    src.load()
                    base = ImageOps.fit(src.convert("RGB"), (WIDTH, HEIGHT), Image.Resampling.LANCZOS)
            except (OSError, ValueError):
                base = None
        if base is None:
            base = Image.new("RGB", (WIDTH, HEIGHT), _hex_to_rgb(color, BACKDROP_BY_KEY["studio"].color))

        self._bg_cache_key = cache_key
        self._bg_cache_img = base
        return base.copy()

    def _scaled_sprite(self, key: str, size: float, mirror: bool, squash: float) -> Image.Image:
        cache_key = (key, round(size, 3), mirror, round(squash, 4))
        cached = self._scale_cache.get(cache_key)
        if cached is not None:
            return cached

        src = self.assets[key]
        if mirror:
            src = src.transpose(Image.Transpose.FLIP_LEFT_RIGHT)
        target_h = max(1, int(round(HEIGHT * VARIANT_BY_KEY[key].fit * size * squash)))
        scale = target_h / src.height
        target_w = max(1, int(round(src.width * scale)))
        sprite = src.resize((target_w, target_h), Image.Resampling.LANCZOS)

        self._scale_cache[cache_key] = sprite
        if len(self._scale_cache) > 12:
            self._scale_cache.pop(next(iter(self._scale_cache)))
        return sprite

    # --- рендер ---

    def _render_loop(self) -> None:
        period = 1.0 / FPS
        next_t = time.perf_counter()
        while not self._stop.is_set():
            now_perf = time.perf_counter()
            if now_perf < next_t:
                if self._stop.wait(next_t - now_perf):
                    break
            next_t += period
            if next_t < now_perf - period:
                next_t = now_perf + period

            frame = self.compose(time.monotonic())
            with self._lock:
                self._latest = frame

            st = self._stream
            if st is not None:
                data = frame.tobytes()
                try:
                    st.queue.put_nowait(data)
                except queue.Full:
                    try:
                        st.queue.get_nowait()
                    except queue.Empty:
                        pass
                    try:
                        st.queue.put_nowait(data)
                    except queue.Full:
                        pass

    # --- виртуальная камера ---

    @property
    def is_streaming(self) -> bool:
        return self._stream is not None

    @property
    def stream_device(self) -> Optional[str]:
        st = self._stream
        return st.label if st else None

    def start_virtual(self, backend: str) -> None:
        self.stop_virtual()
        if pyvirtualcam is None or np is None:
            raise RuntimeError(
                "Не установлены pyvirtualcam и/или numpy.\n\n"
                "Выполни в терминале:\n\npip install pyvirtualcam numpy"
            )
        backend_key = (backend or "").strip()
        backend_arg = backend_key if backend_key in CAMERA_LABEL_BY_KEY else None
        try:
            cam = pyvirtualcam.Camera(
                width=WIDTH, height=HEIGHT, fps=FPS,
                fmt=pyvirtualcam.PixelFormat.RGB,
                backend=backend_arg, print_fps=False,
            )
        except Exception as exc:
            detail = str(exc).strip()
            hint = (
                "Не удалось запустить виртуальную камеру.\n\n"
                "Установи OBS Studio (и один раз нажми в нём «Запуск виртуальной камеры») "
                "или Unity Capture, затем включи камеру снова."
            )
            raise RuntimeError(hint + (f"\n\n{detail}" if detail else "")) from exc

        used_backend = str(getattr(cam, "backend", backend_arg or "obs"))
        label = CAMERA_LABEL_BY_KEY.get(used_backend, used_backend)
        st = _Stream(cam, used_backend, label)
        self._stream = st
        st.thread = threading.Thread(
            target=self._camera_loop, args=(st,), daemon=True, name="furry-virtualcam",
        )
        st.thread.start()

    def stop_virtual(self) -> None:
        st, self._stream = self._stream, None
        if st is None:
            return
        st.stop.set()
        if st.thread is not None:
            st.thread.join(timeout=1.5)
        try:
            st.cam.close()
        except Exception:
            pass

    def stream_problem(self) -> Optional[str]:
        st = self._stream
        if st is None:
            return None
        return st.error

    def _camera_loop(self, st: _Stream) -> None:
        try:
            while not st.stop.is_set():
                try:
                    data = st.queue.get(timeout=0.2)
                except queue.Empty:
                    continue
                frame = np.frombuffer(data, dtype=np.uint8).reshape((HEIGHT, WIDTH, 3))
                st.cam.send(frame)
        except Exception as exc:
            if not st.stop.is_set():
                st.error = str(exc).strip() or exc.__class__.__name__


# --------------------------------------------------------------------------- #
# Настройки
# --------------------------------------------------------------------------- #


def load_settings() -> Settings:
    s = Settings()
    try:
        data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return s
    if not isinstance(data, dict):
        return s
    if data.get("variant") in VARIANT_BY_KEY:
        s.variant = data["variant"]
    if data.get("background") in BACKDROP_BY_KEY:
        s.background = data["background"]
    if isinstance(data.get("background_custom"), str) and data["background_custom"].strip():
        s.background_custom = data["background_custom"].strip()
    if isinstance(data.get("background_image"), str):
        s.background_image = data["background_image"]
    try:
        s.size = min(1.45, max(0.55, float(data.get("size", s.size))))
    except (TypeError, ValueError):
        pass
    for name in ("mirror", "mimic", "breathe"):
        if isinstance(data.get(name), bool):
            setattr(s, name, data[name])
    if isinstance(data.get("device"), str) and data["device"] in CAMERA_LABEL_BY_KEY:
        s.device = data["device"]
    return s


def save_settings(s: Settings) -> None:
    try:
        CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
        tmp = CONFIG_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(asdict(s), ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(CONFIG_PATH)
    except OSError:
        pass


# --------------------------------------------------------------------------- #
# Интерфейс
# --------------------------------------------------------------------------- #


class FurryCamApp(ctk.CTk):
    def __init__(self, assets: dict[str, Image.Image], settings: Settings):
        super().__init__(fg_color=BG)
        self.assets = assets
        self.settings = settings
        self.engine = FurryCamera(assets, settings)
        self._closing = False
        self._save_job: Optional[str] = None
        self._preview_ref: Optional[ctk.CTkImage] = None
        self._thumbs: dict[str, ctk.CTkImage] = {}
        self._variant_buttons: dict[str, ctk.CTkButton] = {}
        self._cameras: list[tuple[str, str]] = []
        self._install_running = False
        self._setup_mode = "pip"
        self._setup_commands = ""
        self._toast_job: Optional[str] = None
        self._meow_proc = None
        self._meow_job: Optional[str] = None
        self._mic_error_shown: Optional[str] = None
        self._meow_wav = None
        self.mic = VirtualMic()

        self.title("FurryCam")
        self.minsize(980, 660)
        width, height = 1140, 740
        x = max(0, (self.winfo_screenwidth() - width) // 2)
        y = max(0, (self.winfo_screenheight() - height) // 2)
        self.geometry(f"{width}x{height}+{x}+{y}")
        self.protocol("WM_DELETE_WINDOW", self._on_close)

        self.f_title = ctk.CTkFont(size=24, weight="bold")
        self.f_h = ctk.CTkFont(size=13, weight="bold")
        self.f = ctk.CTkFont(size=13)
        self.f_small = ctk.CTkFont(size=11)
        self.f_btn = ctk.CTkFont(size=13, weight="bold")
        mono_family = "Consolas" if sys.platform == "win32" else "JetBrains Mono"
        self.f_mono = ctk.CTkFont(family=mono_family, size=11)

        self._build()
        self._refresh_devices()
        self._refresh_variant_buttons()
        self._update_camera_ui()
        self._update_status_row()
        self._refresh_mic_note()
        self._update_mic_ui()

        self.engine.start()
        self._meow_wav = _prepare_meow_wav()
        self.after(60, self._tick_preview)
        self.after(400, self._tick_status)

    # --- сборка окна ---

    def _build(self) -> None:
        self.grid_columnconfigure(0, weight=1)
        self.grid_columnconfigure(1, weight=0)
        self.grid_rowconfigure(0, weight=1)

        left = ctk.CTkFrame(self, fg_color="transparent")
        left.grid(row=0, column=0, sticky="nsew", padx=(18, 10), pady=18)
        left.grid_rowconfigure(0, weight=1)
        left.grid_columnconfigure(0, weight=1)

        self.stage = ctk.CTkFrame(left, fg_color="#0a0908", corner_radius=16)
        self.stage.grid(row=0, column=0, sticky="nsew")
        self.stage.grid_rowconfigure(0, weight=1)
        self.stage.grid_columnconfigure(0, weight=1)

        self.view = ctk.CTkLabel(self.stage, text="", fg_color="transparent")
        self.view.grid(row=0, column=0, sticky="nsew", padx=12, pady=12)

        bar = ctk.CTkFrame(left, fg_color="transparent")
        bar.grid(row=1, column=0, sticky="ew", pady=(12, 0))

        self.cam_dot = ctk.CTkLabel(bar, text="●", text_color=MUTED, font=self.f)
        self.cam_dot.pack(side="left")
        self.cam_status = ctk.CTkLabel(bar, text="Камера не подключена", text_color=MUTED, font=self.f)
        self.cam_status.pack(side="left", padx=(6, 0))

        self.snap_btn = ctk.CTkButton(
            bar, text="Снимок PNG", width=124, height=36, corner_radius=10,
            fg_color=CARD, hover_color=CARD_HOVER, text_color=TEXT,
            border_width=1, border_color=LINE, font=self.f,
            command=self._snapshot,
        )
        self.snap_btn.pack(side="right")

        self.toast = ctk.CTkLabel(bar, text="", text_color=GOOD, font=self.f_small)
        self.toast.pack(side="right", padx=(0, 12))

        self.side = ctk.CTkScrollableFrame(
            self, width=372, fg_color="transparent",
            scrollbar_button_color=LINE, scrollbar_button_hover_color="#4a423a",
        )
        self.side.grid(row=0, column=1, sticky="ns", padx=(0, 14), pady=18)

        head = ctk.CTkFrame(self.side, fg_color="transparent")
        head.pack(fill="x", padx=6, pady=(2, 14))
        ctk.CTkLabel(head, text="FurryCam", font=self.f_title, text_color=TEXT, anchor="w").pack(fill="x")
        ctk.CTkLabel(
            head, text="Веб-камера, которая показывает фурри", font=self.f,
            text_color=MUTED, anchor="w",
        ).pack(fill="x", pady=(2, 0))

        self._build_variant_section()
        self._build_frame_section()
        self._build_mic_section()
        self._build_camera_section()

    def _section(self, title: str) -> ctk.CTkFrame:
        card = ctk.CTkFrame(self.side, fg_color=PANEL, corner_radius=14, border_width=1, border_color="#2a2521")
        card.pack(fill="x", padx=4, pady=(0, 12))
        ctk.CTkLabel(card, text=title, font=self.f_h, text_color=TEXT, anchor="w").pack(fill="x", padx=16, pady=(14, 10))
        body = ctk.CTkFrame(card, fg_color="transparent")
        body.pack(fill="x", padx=14, pady=(0, 14))
        return body

    def _make_thumb(self, key: str) -> ctk.CTkImage:
        canvas = Image.new("RGB", (76, 76), CARD)
        im = ImageOps.contain(self.assets[key], (70, 70), Image.Resampling.LANCZOS)
        canvas.paste(im, ((76 - im.width) // 2, (76 - im.height) // 2), im)
        return ctk.CTkImage(light_image=canvas, dark_image=canvas, size=(76, 76))

    def _build_variant_section(self) -> None:
        body = self._section("Вариация")
        grid = ctk.CTkFrame(body, fg_color="transparent")
        grid.pack(fill="x")
        for i, v in enumerate(VARIANTS):
            grid.grid_columnconfigure(i, weight=1, uniform="variant")
            thumb = self._make_thumb(v.key)
            self._thumbs[v.key] = thumb
            btn = ctk.CTkButton(
                grid, text=v.label, image=thumb, compound="top", width=104, height=126,
                corner_radius=12, border_width=2, border_color=LINE,
                fg_color=CARD, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
                command=lambda k=v.key: self._select_variant(k),
            )
            pad_left = 0 if i == 0 else 4
            pad_right = 0 if i == len(VARIANTS) - 1 else 4
            btn.grid(row=0, column=i, sticky="ew", padx=(pad_left, pad_right))
            self._variant_buttons[v.key] = btn

    def _build_frame_section(self) -> None:
        body = self._section("Кадр")

        row = ctk.CTkFrame(body, fg_color="transparent")
        row.pack(fill="x")
        ctk.CTkLabel(row, text="Размер", font=self.f, text_color=TEXT).pack(side="left")
        self.size_value = ctk.CTkLabel(
            row, text=f"{int(round(self.settings.size * 100))}%", font=self.f, text_color=MUTED,
        )
        self.size_value.pack(side="right")

        self.size_slider = ctk.CTkSlider(
            body, from_=0.55, to=1.45, number_of_steps=90, height=20,
            progress_color=ACCENT, button_color=TEXT, button_hover_color="#ffffff",
            fg_color="#3a332d", command=self._on_size,
        )
        self.size_slider.set(self.settings.size)
        self.size_slider.pack(fill="x", pady=(8, 12))

        ctk.CTkLabel(body, text="Фон", font=self.f, text_color=TEXT, anchor="w").pack(fill="x", pady=(0, 6))
        self.bg_seg = ctk.CTkSegmentedButton(
            body, values=[b.label for b in BACKDROPS], height=34, corner_radius=10,
            fg_color=CARD, selected_color=ACCENT, selected_hover_color=ACCENT_HOVER,
            unselected_color=CARD, unselected_hover_color=CARD_HOVER,
            text_color=TEXT, font=self.f, command=self._on_background,
        )
        self.bg_seg.set(BACKDROP_BY_KEY[self.settings.background].label)
        self.bg_seg.pack(fill="x", pady=(0, 8))

        custom_row = ctk.CTkFrame(body, fg_color="transparent")
        custom_row.pack(fill="x", pady=(0, 4))
        self.bg_image_btn = ctk.CTkButton(
            custom_row, text="Картинка…", height=32, corner_radius=9,
            fg_color=CARD, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
            border_width=1, border_color=LINE, command=self._pick_bg_image,
        )
        self.bg_image_btn.pack(side="left", fill="x", expand=True)
        self.bg_color_btn = ctk.CTkButton(
            custom_row, text="Цвет…", height=32, corner_radius=9,
            fg_color=CARD, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
            border_width=1, border_color=LINE, command=self._pick_bg_color,
        )
        self.bg_color_btn.pack(side="left", fill="x", expand=True, padx=(6, 0))

        self.custom_bg_note = ctk.CTkLabel(
            body, text="", font=self.f_small, text_color=MUTED, anchor="w", wraplength=306,
        )
        self.custom_bg_note.pack(fill="x", pady=(0, 8))
        self._refresh_custom_bg_ui()

        self.mirror_sw = self._switch_row(body, "Отразить зеркально", self.settings.mirror, self._on_mirror)
        self.mimic_sw = self._switch_row(body, "Живая мимика", self.settings.mimic, self._on_mimic)
        self.breathe_sw = self._switch_row(body, "Дыхание", self.settings.breathe, self._on_breathe)

    def _switch_row(self, parent, text: str, value: bool, command) -> ctk.CTkSwitch:
        row = ctk.CTkFrame(parent, fg_color="transparent")
        row.pack(fill="x", pady=5)
        ctk.CTkLabel(row, text=text, font=self.f, text_color=TEXT).pack(side="left")
        sw = ctk.CTkSwitch(
            row, text="", width=44, switch_width=40, switch_height=22,
            progress_color=ACCENT, button_color=TEXT, button_hover_color="#ffffff",
            fg_color="#3a332d", command=command,
        )
        if value:
            sw.select()
        sw.pack(side="right")
        return sw

    def _build_mic_section(self) -> None:
        body = self._section("Эмуляция микрофона")
        ctk.CTkLabel(
            body,
            text="Виртуальный микрофон FurryMic работает через VB-Audio Virtual Cable: в кабель идёт тишина, а по кнопке «Мяу» — boykisser-meow.mp3. В Discord и OBS выбирай микрофон «CABLE Output».",
            font=self.f_small, text_color=MUTED, justify="left", anchor="w", wraplength=306,
        ).pack(fill="x", pady=(0, 8))

        self.mic_note = ctk.CTkLabel(
            body, text="", font=self.f_small, text_color=MUTED,
            justify="left", anchor="w", wraplength=306,
        )
        self.mic_note.pack(fill="x", pady=(0, 8))

        status_row = ctk.CTkFrame(body, fg_color="transparent")
        status_row.pack(fill="x", pady=(0, 10))
        self.mic_dot = ctk.CTkLabel(status_row, text="●", text_color=MUTED, font=self.f)
        self.mic_dot.pack(side="left")
        self.mic_status = ctk.CTkLabel(status_row, text="Микрофон выключен", text_color=MUTED, font=self.f)
        self.mic_status.pack(side="left", padx=(6, 0))

        self.meow_btn = ctk.CTkButton(
            body, text="Мяу", height=40, corner_radius=10,
            fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#161311", font=self.f_btn,
            command=self._meow,
        )
        self.meow_btn.pack(fill="x", pady=(0, 8))

        self.mic_toggle = ctk.CTkButton(
            body, text="Включить микрофон", height=36, corner_radius=10,
            fg_color=CARD, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
            border_width=1, border_color=LINE, command=self._toggle_mic,
        )
        self.mic_toggle.pack(fill="x")

    def _build_camera_section(self) -> None:
        body = self._section("Виртуальная камера")

        self.cam_note = ctk.CTkLabel(
            body, text="", font=self.f_small, text_color=MUTED,
            justify="left", anchor="w", wraplength=306,
        )
        self.cam_note.pack(fill="x", pady=(0, 8))

        dev_row = ctk.CTkFrame(body, fg_color="transparent")
        dev_row.pack(fill="x")
        self.device_box = ctk.CTkComboBox(
            dev_row, values=[label for _, label in CAMERA_BACKENDS], width=190, height=34, corner_radius=10,
            fg_color=CARD, border_color=LINE, button_color=CARD_HOVER, button_hover_color="#3a332d",
            dropdown_fg_color=PANEL, dropdown_hover_color=CARD_HOVER, dropdown_text_color=TEXT,
            text_color=TEXT, font=self.f, command=self._on_device_pick,
        )
        self.device_box.pack(side="left", fill="x", expand=True)
        self.device_box.set(CAMERA_LABEL_BY_KEY.get(self.settings.device, CAMERA_BACKENDS[0][1]))

        self.refresh_btn = ctk.CTkButton(
            dev_row, text="Обновить", width=82, height=34, corner_radius=10,
            fg_color=CARD, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
            command=self._refresh_devices_clicked,
        )
        self.refresh_btn.pack(side="left", padx=(6, 0))

        self.toggle_btn = ctk.CTkButton(
            body, text="Включить камеру", height=40, corner_radius=10,
            fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#161311", font=self.f_btn,
            command=self._toggle_camera,
        )
        self.toggle_btn.pack(fill="x", pady=(10, 0))

        self.setup_box = ctk.CTkFrame(body, fg_color=CARD, corner_radius=10)
        inner = ctk.CTkFrame(self.setup_box, fg_color="transparent")
        inner.pack(fill="x", padx=12, pady=12)

        self.setup_title = ctk.CTkLabel(
            inner, text="", font=self.f_h, text_color=WARN, anchor="w",
        )
        self.setup_title.pack(fill="x")
        self.setup_text = ctk.CTkLabel(
            inner, text="", font=self.f_small, text_color=MUTED,
            justify="left", anchor="w", wraplength=280,
        )
        self.setup_text.pack(fill="x", pady=(4, 8))

        self.setup_code = ctk.CTkLabel(
            inner, text="", font=self.f_mono, text_color=TEXT,
            justify="left", anchor="w", wraplength=290,
        )
        self.setup_code.pack(fill="x", pady=(0, 10))

        btn_row = ctk.CTkFrame(inner, fg_color="transparent")
        btn_row.pack(fill="x")
        self.copy_btn = ctk.CTkButton(
            btn_row, text="Скопировать", height=32, corner_radius=9,
            fg_color=PANEL, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
            command=self._copy_setup_commands,
        )
        self.copy_btn.pack(side="left", fill="x", expand=True)
        self.install_btn = ctk.CTkButton(
            btn_row, text="Установить pip", height=32, corner_radius=9,
            fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#161311", font=self.f_btn,
            command=self._install_clicked,
        )
        self.install_btn.pack(side="left", fill="x", expand=True, padx=(8, 0))

    # --- обновление интерфейса ---

    def _refresh_variant_buttons(self) -> None:
        for key, btn in self._variant_buttons.items():
            active = key == self.settings.variant
            btn.configure(
                border_color=ACCENT if active else LINE,
                fg_color=CARD_ACTIVE if active else CARD,
            )

    def _refresh_devices(self) -> None:
        self._cameras = available_cameras()
        deps_ok = _pyvirtualcam_available()
        labels = [label for _, label in self._cameras]
        if not labels:
            labels = [label for _, label in CAMERA_BACKENDS]
        keys = [key for key, _ in self._cameras]

        if self._cameras:
            if self.settings.device not in keys:
                self.settings.device = keys[0]
        elif self.settings.device not in CAMERA_LABEL_BY_KEY:
            self.settings.device = "obs"

        self.device_box.configure(values=labels)
        self.device_box.set(CAMERA_LABEL_BY_KEY.get(self.settings.device, labels[0]))

        if self._cameras:
            self.setup_box.pack_forget()
            listing = ", ".join(label for _, label in self._cameras)
            self.cam_note.configure(text=f"Найдено: {listing}. Камера видна другим приложениям.")
        elif not deps_ok:
            self._setup_mode = "pip"
            self._setup_commands = "pip install pyvirtualcam numpy\nwinget install OBSProject.OBSStudio"
            self.setup_title.configure(text="Не установлены pyvirtualcam / numpy")
            self.setup_text.configure(
                text="Они передают кадры в виртуальную камеру. Установи пакеты и драйвер (OBS Studio или Unity Capture):",
            )
            self.setup_code.configure(text=self._setup_commands)
            self.install_btn.configure(text="Установить pip")
            self.cam_note.configure(
                text="Нужны pyvirtualcam и драйвер виртуальной камеры, поэтому система пока не видит FurryCam.",
            )
            self.setup_box.pack(fill="x", pady=(10, 0))
        else:
            self._setup_mode = "obs"
            self._setup_commands = f"winget install OBSProject.OBSStudio\n{UNITY_CAPTURE_URL}"
            self.setup_title.configure(text="Не найден драйвер виртуальной камеры")
            self.setup_text.configure(
                text="pyvirtualcam установлен. Установи OBS Studio (запусти в нём виртуальную камеру) или Unity Capture:",
            )
            self.setup_code.configure(text=self._setup_commands)
            self.install_btn.configure(text="Скачать OBS")
            self.cam_note.configure(
                text="Драйвер виртуальной камеры не найден (нужен OBS Virtual Camera или Unity Capture).",
            )
            self.setup_box.pack(fill="x", pady=(10, 0))
        self._update_camera_ui()

    def _refresh_devices_clicked(self) -> None:
        self._refresh_devices()
        self._toast("Список устройств обновлён")

    def _update_camera_ui(self) -> None:
        streaming = self.engine.is_streaming
        self.toggle_btn.configure(
            text="Остановить камеру" if streaming else "Включить камеру",
            fg_color=CARD_ACTIVE if streaming else ACCENT,
            hover_color=CARD_HOVER if streaming else ACCENT_HOVER,
            text_color=TEXT if streaming else "#161311",
            border_width=1 if streaming else 0,
            border_color=LINE,
        )

    def _update_status_row(self) -> None:
        if self.engine.is_streaming:
            device = self.engine.stream_device
            self.cam_dot.configure(text_color=GOOD)
            self.cam_status.configure(text=f"LIVE · {device} · 640x480 · 30 fps", text_color=TEXT)
        elif self._install_running:
            self.cam_dot.configure(text_color=WARN)
            self.cam_status.configure(text="Устанавливаю зависимости…", text_color=MUTED)
        else:
            self.cam_dot.configure(text_color=MUTED)
            self.cam_status.configure(text="Камера не подключена", text_color=MUTED)

    def _toast(self, text: str, color: str = GOOD) -> None:
        if self._toast_job is not None:
            self.after_cancel(self._toast_job)
            self._toast_job = None
        self.toast.configure(text=text, text_color=color)
        self._toast_job = self.after(6000, self._clear_toast)

    def _clear_toast(self) -> None:
        self._toast_job = None
        if not self._closing:
            self.toast.configure(text="")

    # --- таймеры ---

    def _tick_preview(self) -> None:
        if self._closing:
            return
        frame = self.engine.latest()
        if frame is not None:
            vw = self.view.winfo_width()
            vh = self.view.winfo_height()
            if vw > 60 and vh > 60:
                img = ImageOps.contain(frame, (vw - 2, vh - 2), Image.Resampling.LANCZOS)
                cimg = ctk.CTkImage(light_image=img, dark_image=img, size=img.size)
                self._preview_ref = cimg
                self.view.configure(image=cimg)
        self.after(PREVIEW_MS, self._tick_preview)

    def _tick_status(self) -> None:
        if self._closing:
            return
        problem = self.engine.stream_problem()
        if problem:
            device = self.engine.stream_device
            self.engine.stop_virtual()
            self._update_camera_ui()
            self._update_status_row()
            self._toast("Виртуальная камера остановилась", WARN)
            messagebox.showerror(
                "FurryCam",
                f"Не удалось отдавать кадры в {device}:\n\n{problem}",
                parent=self,
            )
        else:
            self._update_status_row()

        mic_problem = self.mic.problem()
        if mic_problem and mic_problem != self._mic_error_shown:
            self._mic_error_shown = mic_problem
            self.mic.stop()
            self._refresh_mic_note()
            self._update_mic_ui()
            self._toast("Виртуальный микрофон остановился", WARN)
            messagebox.showerror(
                "FurryCam",
                f"Виртуальный микрофон не смог работать:\n\n{mic_problem}",
                parent=self,
            )
        self.after(400, self._tick_status)

    # --- действия ---

    def _select_variant(self, key: str) -> None:
        self.settings.variant = key
        self._refresh_variant_buttons()
        self._schedule_save()

    def _on_size(self, value: float) -> None:
        self.settings.size = round(float(value), 2)
        self.size_value.configure(text=f"{int(round(self.settings.size * 100))}%")
        self._schedule_save()

    def _on_background(self, label: str) -> None:
        self.settings.background = BG_BY_LABEL[label]
        self._schedule_save()

    def _refresh_custom_bg_ui(self) -> None:
        s = self.settings
        if s.background_image:
            text = f"Свой фон: {Path(s.background_image).name}"
        else:
            text = f"Свой фон: цвет {s.background_custom}"
        self.custom_bg_note.configure(text=text)

    def _pick_bg_image(self) -> None:
        initial = None
        if self.settings.background_image:
            candidate = Path(self.settings.background_image).parent
            # Временные папки не предлагаем: там может лежать чужой/случайный файл.
            if candidate.is_dir() and not _is_temp_path(candidate):
                initial = candidate
        if initial is None:
            for name in ("Pictures", "Изображения", "OneDrive"):
                candidate = Path.home() / name
                if name == "OneDrive":
                    candidate = candidate / "Pictures"
                if candidate.is_dir():
                    initial = candidate
                    break
        if initial is None:
            initial = Path.home()
        path = filedialog.askopenfilename(
            parent=self,
            title="Фон для камеры",
            initialdir=str(initial),
            filetypes=[
                ("Картинки", "*.png *.jpg *.jpeg *.webp *.bmp *.gif"),
                ("Все файлы", "*"),
            ],
        )
        if not path:
            return
        self.settings.background_image = path
        self.settings.background = "custom"
        self.bg_seg.set(BACKDROP_BY_KEY["custom"].label)
        self._refresh_custom_bg_ui()
        self._schedule_save()

    def _pick_bg_color(self) -> None:
        _, hex_color = colorchooser.askcolor(
            color=self.settings.background_custom, parent=self, title="Цвет фона",
        )
        if not hex_color:
            return
        self.settings.background_custom = hex_color
        self.settings.background_image = ""
        self.settings.background = "custom"
        self.bg_seg.set(BACKDROP_BY_KEY["custom"].label)
        self._refresh_custom_bg_ui()
        self._schedule_save()

    def _on_mirror(self) -> None:
        self.settings.mirror = bool(self.mirror_sw.get())
        self._schedule_save()

    def _on_mimic(self) -> None:
        self.settings.mimic = bool(self.mimic_sw.get())
        self._schedule_save()

    def _on_breathe(self) -> None:
        self.settings.breathe = bool(self.breathe_sw.get())
        self._schedule_save()

    def _on_device_pick(self, value: str) -> None:
        key = CAMERA_KEY_BY_LABEL.get(value.strip())
        if key:
            self.settings.device = key
            self._schedule_save()

    def _refresh_mic_note(self) -> None:
        try:
            import sounddevice  # noqa: F401
            sd_ok = True
        except Exception:
            sd_ok = False
        devices = virtual_mic_devices()
        if devices:
            self.mic_note.configure(
                text=f"Кабель: {devices[0][1]}. В Discord и OBS выбирай микрофон «CABLE Output».",
            )
        elif not sd_ok:
            self.mic_note.configure(
                text=f"Нужны sounddevice (pip install sounddevice) и VB-Audio Virtual Cable: {VB_CABLE_URL}",
            )
        else:
            self.mic_note.configure(
                text=f"Не найден кабель VB-Audio Virtual Cable. Установи его с {VB_CABLE_URL} и перезапусти FurryCam.",
            )

    def _update_mic_ui(self) -> None:
        problem = self.mic.problem()
        if self.mic.running:
            self.mic_dot.configure(text_color=GOOD)
            self.mic_status.configure(text=f"LIVE · {MIC_LABEL} · 44.1 kHz", text_color=TEXT)
            self.mic_toggle.configure(
                text="Остановить микрофон", fg_color=CARD_ACTIVE, hover_color=CARD_HOVER,
                text_color=TEXT, border_color=LINE,
            )
        elif problem:
            self.mic_dot.configure(text_color=WARN)
            self.mic_status.configure(text="Ошибка микрофона", text_color=WARN)
            self.mic_toggle.configure(
                text="Включить микрофон", fg_color=CARD, hover_color=CARD_HOVER,
                text_color=TEXT, border_color=LINE,
            )
        else:
            self.mic_dot.configure(text_color=MUTED)
            self.mic_status.configure(text="Микрофон выключен", text_color=MUTED)
            self.mic_toggle.configure(
                text="Включить микрофон", fg_color=CARD, hover_color=CARD_HOVER,
                text_color=TEXT, border_color=LINE,
            )

    def _toggle_mic(self) -> None:
        if self.mic.running:
            self.mic.stop()
            self._update_mic_ui()
            return
        self._mic_error_shown = None
        try:
            self.mic.start()
        except Exception as exc:
            self._refresh_mic_note()
            messagebox.showerror("FurryCam", str(exc), parent=self)
            return
        self._refresh_mic_note()
        self._update_mic_ui()
        self._toast(f"Микрофон {MIC_LABEL} включён")

    def _meow(self) -> None:
        if self._meow_job is not None:
            return
        if not MEOW_FILE.exists():
            messagebox.showerror("FurryCam", f"Не найден звук:\n{MEOW_FILE}", parent=self)
            return
        proc = _play_meow_audio(self._meow_wav)
        if proc is None and not self.mic.running:
            messagebox.showerror(
                "FurryCam",
                "Не удалось включить звук. Проверь, что файл boykisser-meow.mp3 не повреждён, а в системе есть аудиовыход.",
                parent=self,
            )
            return
        self._meow_proc = proc
        self.mic.trigger()
        self.engine.trigger_meow()
        self.meow_btn.configure(text="Мяу-мяу…", state="disabled")
        self._meow_job = self.after(MEOW_DURATION_MS, self._meow_done)

    def _meow_done(self) -> None:
        self._meow_job = None
        self.meow_btn.configure(text="Мяу", state="normal")
        self._meow_proc = None

    def _toggle_camera(self) -> None:
        if self.engine.is_streaming:
            self.engine.stop_virtual()
            self._update_camera_ui()
            self._update_status_row()
            return

        label = self.device_box.get().strip()
        backend = CAMERA_KEY_BY_LABEL.get(label) or (
            self.settings.device if self.settings.device in CAMERA_LABEL_BY_KEY else "obs"
        )
        self.settings.device = backend
        self._schedule_save()
        try:
            self.engine.start_virtual(backend)
        except Exception as exc:
            messagebox.showerror("FurryCam", str(exc), parent=self)
            return
        self._update_camera_ui()
        self._update_status_row()

    def _snapshot(self) -> None:
        frame = self.engine.latest()
        if frame is None:
            return
        try:
            SNAPSHOT_DIR.mkdir(parents=True, exist_ok=True)
            name = datetime.now().strftime("furrycam-%Y%m%d-%H%M%S.png")
            path = SNAPSHOT_DIR / name
            frame.save(path)
        except OSError as exc:
            self._toast(f"Не удалось сохранить снимок: {exc}", WARN)
            return
        self._toast(f"Снимок: snapshots/{name}")

    def _copy_setup_commands(self) -> None:
        try:
            self.clipboard_clear()
            self.clipboard_append(self._setup_commands)
            self.update_idletasks()
        except Exception:
            pass
        self._toast("Команды скопированы в буфер обмена")

    def _install_clicked(self) -> None:
        if self._install_running:
            return
        if self._setup_mode == "obs":
            webbrowser.open(OBS_DOWNLOAD_URL)
            self._toast("Открыта страница загрузки OBS Studio")
            return
        confirmed = messagebox.askyesno(
            "FurryCam",
            "Установить пакеты pyvirtualcam и numpy через pip?\n\nПонадобится интернет.",
            parent=self,
        )
        if not confirmed:
            return

        self._install_running = True
        self.install_btn.configure(text="Установка…", state="disabled")
        self._update_status_row()
        cmd = [sys.executable, "-m", "pip", "install", "--user", "--upgrade", "pyvirtualcam", "numpy"]
        flags = _subprocess_flags()

        def worker() -> None:
            try:
                res = subprocess.run(
                    cmd, capture_output=True, text=True, timeout=600, creationflags=flags,
                )
                lines = (res.stderr or res.stdout or "").strip().splitlines()
                self.after(0, lambda: self._install_done(res.returncode == 0, "\n".join(lines[-4:])))
            except Exception as exc:
                self.after(0, lambda err=str(exc): self._install_done(False, err))

        threading.Thread(target=worker, daemon=True, name="furry-install").start()

    def _install_done(self, ok: bool, message: str) -> None:
        if self._closing:
            return
        self._install_running = False
        self.install_btn.configure(text="Установить pip", state="normal")
        if ok:
            _import_deps()
            self._refresh_devices()
            if self._cameras:
                self._toast("pyvirtualcam готов")
            else:
                self._toast("Теперь установи драйвер камеры", WARN)
        else:
            self.cam_note.configure(text="Не удалось установить pyvirtualcam и numpy.")
            self._toast("Установка не удалась", WARN)
            if message:
                messagebox.showerror("FurryCam", f"Установка не удалась:\n\n{message}", parent=self)
        self._update_camera_ui()
        self._update_status_row()

    # --- настройки и закрытие ---

    def _schedule_save(self) -> None:
        if self._save_job is not None:
            self.after_cancel(self._save_job)
        self._save_job = self.after(350, self._save_now)

    def _save_now(self) -> None:
        self._save_job = None
        save_settings(self.settings)

    def _on_close(self) -> None:
        self._closing = True
        if self._save_job is not None:
            self.after_cancel(self._save_job)
            self._save_job = None
        if self._toast_job is not None:
            self.after_cancel(self._toast_job)
            self._toast_job = None
        if self._meow_job is not None:
            self.after_cancel(self._meow_job)
            self._meow_job = None
        if self._meow_proc is not None and self._meow_proc.poll() is None:
            try:
                self._meow_proc.terminate()
            except Exception:
                pass
        save_settings(self.settings)
        self.mic.stop()
        self.engine.shutdown()
        self.destroy()


def _enable_windows_dpi_awareness() -> None:
    if sys.platform != "win32":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


def main() -> int:
    _enable_windows_dpi_awareness()
    ctk.set_appearance_mode("dark")
    ctk.set_default_color_theme("blue")

    try:
        assets = load_assets()
    except FileNotFoundError as exc:
        import tkinter as tk

        root = tk.Tk()
        root.withdraw()
        messagebox.showerror("FurryCam", "Не найдены картинки:\n" + str(exc))
        root.destroy()
        return 1

    settings = load_settings()
    app = FurryCamApp(assets, settings)
    app.mainloop()
    return 0


if __name__ == "__main__":
    sys.exit(main())
