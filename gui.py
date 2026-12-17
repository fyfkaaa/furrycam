#!/usr/bin/env python3
"""FurryCam: веб-камера с фурри на customtkinter.

Кадры рисуются в 640x480 при 30 fps, показываются в окне и могут
отдаваться в v4l2loopback-устройство (/dev/videoN) как настоящая веб-камера.
"""

from __future__ import annotations

import errno
import fcntl
import glob
import json
import math
import os
import queue
import random
import shutil
import subprocess
import sys
import threading
import time
from dataclasses import asdict, dataclass
from datetime import datetime
from pathlib import Path
from typing import Optional

import customtkinter as ctk
from PIL import Image, ImageDraw, ImageFilter, ImageOps
from tkinter import colorchooser, filedialog, messagebox

APP_DIR = Path(__file__).resolve().parent
CONFIG_PATH = Path.home() / ".config" / "furrycam" / "settings.json"
SNAPSHOT_DIR = APP_DIR / "snapshots"
MEOW_FILE = APP_DIR / "boykisser-meow.mp3"
MEOW_CACHE = Path.home() / ".cache" / "furrycam" / "meow.wav"
# Два «мяу» в boykisser-meow.mp3, секунды от начала файла.
MEOW_WINDOWS = ((0.72, 1.30), (1.80, 2.38))
MEOW_DURATION_MS = 2500

# Виртуальный микрофон: модуль module-pipe-source читает PCM из FIFO,
# который заполняет наше приложение (тишина + звук «мяу» по кнопке).
SAMPLE_RATE = 44100
CHANNELS = 2
CHUNK_FRAMES = 882  # 20 мс
CHUNK_BYTES = CHUNK_FRAMES * CHANNELS * 2
CHUNK_SECONDS = CHUNK_FRAMES / SAMPLE_RATE
MIC_SOURCE_NAME = "furrycam_mic"
MIC_LABEL = "FurryMic"
MEOW_RAW_CACHE = Path.home() / ".cache" / "furrycam" / "meow.raw"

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
# Движок камеры
# --------------------------------------------------------------------------- #


class _Stream:
    def __init__(self, proc: subprocess.Popen, device: str):
        self.proc = proc
        self.device = device
        self.queue: queue.Queue = queue.Queue(maxsize=3)
        self.stop = threading.Event()
        self.stderr: list[str] = []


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
        return st.device if st else None

    def start_virtual(self, device: str) -> None:
        self.stop_virtual()
        if not os.path.exists(device):
            raise RuntimeError(f"Устройство {device} не найдено. Загрузи модуль v4l2loopback.")
        ffmpeg = shutil.which("ffmpeg")
        if not ffmpeg:
            raise RuntimeError("ffmpeg не найден. Установи его: sudo pacman -S ffmpeg")

        cmd = [
            ffmpeg, "-hide_banner", "-loglevel", "error",
            "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{WIDTH}x{HEIGHT}", "-r", str(FPS), "-i", "-",
            "-pix_fmt", "yuyv422", "-f", "v4l2", device,
        ]
        proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            bufsize=0,
        )
        st = _Stream(proc, device)
        self._stream = st
        threading.Thread(target=self._writer_loop, args=(st,), daemon=True, name="furry-v4l2-writer").start()
        threading.Thread(target=self._drain_stderr, args=(st,), daemon=True, name="furry-v4l2-log").start()

    def stop_virtual(self) -> None:
        st, self._stream = self._stream, None
        if st is None:
            return
        st.stop.set()
        proc = st.proc
        try:
            if proc.stdin:
                proc.stdin.close()
        except OSError:
            pass
        try:
            proc.wait(timeout=1.5)
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:
                proc.wait(timeout=1.5)
            except subprocess.TimeoutExpired:
                proc.kill()
                try:
                    proc.wait(timeout=1.0)
                except subprocess.TimeoutExpired:
                    pass

    def stream_problem(self) -> Optional[str]:
        st = self._stream
        if st is None:
            return None
        code = st.proc.poll()
        if code is None:
            return None
        tail = " ".join(st.stderr[-2:]).strip()
        return tail or f"ffmpeg завершился с кодом {code}"

    def _writer_loop(self, st: _Stream) -> None:
        stdin = st.proc.stdin
        while not st.stop.is_set():
            try:
                data = st.queue.get(timeout=0.2)
            except queue.Empty:
                if st.proc.poll() is not None:
                    break
                continue
            try:
                stdin.write(data)
                stdin.flush()
            except (OSError, ValueError):
                break

    def _drain_stderr(self, st: _Stream) -> None:
        try:
            for raw in iter(st.proc.stderr.readline, b""):
                line = raw.decode("utf-8", "replace").strip()
                if line:
                    st.stderr.append(line)
                    del st.stderr[:-4]
        except (OSError, ValueError):
            pass


# --------------------------------------------------------------------------- #
# Система и настройки
# --------------------------------------------------------------------------- #


def loopback_devices() -> list[tuple[str, str]]:
    found: list[tuple[str, str]] = []
    for sysfs in sorted(glob.glob("/sys/class/video4linux/video*")):
        try:
            name = (Path(sysfs) / "name").read_text(encoding="utf-8", errors="replace").strip()
        except OSError:
            continue
        low = name.lower()
        if "loopback" in low or "furrycam" in low or "dummy" in low:
            found.append((f"/dev/{Path(sysfs).name}", name))
    return found


def _decode_meow_pcm() -> bytes:
    """PCM s16le 44.1 kHz стерео из boykisser-meow.mp3 (с кэшем)."""
    if not MEOW_FILE.exists():
        return b""
    try:
        if MEOW_RAW_CACHE.exists() and MEOW_RAW_CACHE.stat().st_mtime >= MEOW_FILE.stat().st_mtime:
            cached = MEOW_RAW_CACHE.read_bytes()
            if cached:
                return cached
        ffmpeg = shutil.which("ffmpeg")
        if not ffmpeg:
            return b""
        res = subprocess.run(
            [
                ffmpeg, "-v", "error", "-i", str(MEOW_FILE),
                "-f", "s16le", "-acodec", "pcm_s16le",
                "-ar", str(SAMPLE_RATE), "-ac", str(CHANNELS), "-",
            ],
            capture_output=True, timeout=20,
        )
        if res.returncode != 0 or not res.stdout:
            return b""
        MEOW_RAW_CACHE.parent.mkdir(parents=True, exist_ok=True)
        MEOW_RAW_CACHE.write_bytes(res.stdout)
        return res.stdout
    except (OSError, subprocess.SubprocessError):
        return b""


class VirtualMic:
    """Виртуальный микрофон FurryMic поверх PipeWire/PulseAudio."""

    def __init__(self) -> None:
        self.fifo = Path.home() / ".cache" / "furrycam" / "mic.fifo"
        self.module_id: Optional[str] = None
        self._thread: Optional[threading.Thread] = None
        self._stop = threading.Event()
        self._pcm = b""
        self._pos = 0
        self._lock = threading.Lock()
        self._pactl = shutil.which("pactl") or "pactl"

    @property
    def running(self) -> bool:
        return self.module_id is not None

    def start(self) -> None:
        if self.module_id is not None:
            return
        if not shutil.which("pactl"):
            raise RuntimeError("pactl не найден. Виртуальному микрофону нужен PipeWire/PulseAudio.")
        pcm = _decode_meow_pcm()
        if not pcm:
            raise RuntimeError("Не удалось декодировать boykisser-meow.mp3. Нужен ffmpeg и файл звука рядом с gui.py.")

        self.fifo.parent.mkdir(parents=True, exist_ok=True)
        try:
            self.fifo.unlink()
        except FileNotFoundError:
            pass
        os.mkfifo(self.fifo)
        self._unload_stale()

        res = subprocess.run(
            [
                self._pactl, "load-module", "module-pipe-source",
                f"source_name={MIC_SOURCE_NAME}", f"file={self.fifo}",
                "format=s16le", f"rate={SAMPLE_RATE}", f"channels={CHANNELS}",
                f"source_properties=device.description={MIC_LABEL}",
            ],
            capture_output=True, text=True, timeout=10,
        )
        module_id = res.stdout.strip()
        if res.returncode != 0 or not module_id.isdigit():
            detail = (res.stderr or res.stdout or "").strip()
            try:
                self.fifo.unlink()
            except OSError:
                pass
            raise RuntimeError("Не удалось создать виртуальный микрофон" + (f": {detail}" if detail else ""))

        self.module_id = module_id
        self._pcm = pcm
        with self._lock:
            self._pos = len(pcm)
        self._stop.clear()
        self._thread = threading.Thread(target=self._run, daemon=True, name="furry-mic")
        self._thread.start()

    def stop(self) -> None:
        module_id, self.module_id = self.module_id, None
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=1.0)
            self._thread = None
        if module_id is not None:
            try:
                subprocess.run([self._pactl, "unload-module", module_id], capture_output=True, timeout=5)
            except (OSError, subprocess.SubprocessError):
                pass
        try:
            self.fifo.unlink()
        except OSError:
            pass

    def trigger(self) -> None:
        if not self.running:
            return
        with self._lock:
            self._pos = 0

    def _unload_stale(self) -> None:
        try:
            res = subprocess.run(
                [self._pactl, "list", "short", "modules"],
                capture_output=True, text=True, timeout=5,
            )
        except (OSError, subprocess.SubprocessError):
            return
        for line in res.stdout.splitlines():
            parts = line.split("\t")
            if len(parts) >= 3 and parts[1] == "module-pipe-source" and str(self.fifo) in parts[2]:
                try:
                    subprocess.run([self._pactl, "unload-module", parts[0]], capture_output=True, timeout=5)
                except (OSError, subprocess.SubprocessError):
                    pass

    def _next_chunk(self, silence: bytes) -> bytes:
        with self._lock:
            if not self._pcm or self._pos >= len(self._pcm):
                return silence
            piece = self._pcm[self._pos:self._pos + CHUNK_BYTES]
            self._pos += len(piece)
        if len(piece) < CHUNK_BYTES:
            piece += bytes(CHUNK_BYTES - len(piece))
        return piece

    def _run(self) -> None:
        silence = bytes(CHUNK_BYTES)
        fd = -1
        while not self._stop.is_set():
            if fd < 0:
                try:
                    fd = os.open(self.fifo, os.O_WRONLY | os.O_NONBLOCK)
                except OSError:
                    self._stop.wait(0.05)
                    continue
                try:
                    fcntl.fcntl(fd, fcntl.F_SETPIPE_SZ, 4096)
                except OSError:
                    pass
            chunk = self._next_chunk(silence)
            try:
                os.write(fd, chunk)
            except BlockingIOError:
                pass  # в буфере ещё старые сэмплы, свежий кусок выбрасываем
            except OSError:
                try:
                    os.close(fd)
                except OSError:
                    pass
                fd = -1
            self._stop.wait(CHUNK_SECONDS)
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass


def _prepare_meow_wav() -> Optional[Path]:
    """Декодирует mp3 в wav для паузы без задержки; None, если не вышло."""
    if not MEOW_FILE.exists():
        return None
    try:
        if MEOW_CACHE.exists() and MEOW_CACHE.stat().st_mtime >= MEOW_FILE.stat().st_mtime:
            return MEOW_CACHE
        ffmpeg = shutil.which("ffmpeg")
        if not ffmpeg:
            return None
        MEOW_CACHE.parent.mkdir(parents=True, exist_ok=True)
        tmp = MEOW_CACHE.with_suffix(".tmp.wav")
        subprocess.run(
            [ffmpeg, "-v", "error", "-y", "-i", str(MEOW_FILE), "-ar", "44100", "-ac", "2", str(tmp)],
            check=True, timeout=20,
        )
        tmp.replace(MEOW_CACHE)
        return MEOW_CACHE
    except (OSError, subprocess.SubprocessError):
        return None


def _play_meow_audio(wav: Optional[Path]) -> Optional[subprocess.Popen]:
    candidates: list[list[str]] = []
    if wav is not None:
        candidates.append(["paplay", str(wav)])
        candidates.append(["pw-play", str(wav)])
    candidates.append(["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet", str(MEOW_FILE)])
    candidates.append(["mpv", "--no-video", "--really-quiet", "--no-terminal", str(MEOW_FILE)])
    for cmd in candidates:
        if not shutil.which(cmd[0]):
            continue
        try:
            return subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except OSError:
            continue
    return None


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
    if isinstance(data.get("device"), str):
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
        self._devices: list[tuple[str, str]] = []
        self._install_running = False
        self._toast_job: Optional[str] = None
        self._meow_proc: Optional[subprocess.Popen] = None
        self._meow_job: Optional[str] = None
        self._meow_wav = _prepare_meow_wav()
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
        self.f_mono = ctk.CTkFont(family="JetBrains Mono", size=11)

        self._build()
        self._refresh_devices()
        self._refresh_variant_buttons()
        self._update_camera_ui()
        self._update_status_row()
        self._update_mic_ui()

        self.engine.start()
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
            text="Виртуальный микрофон FurryMic появится в Discord, браузере и OBS. В него идёт тишина, а по кнопке «Мяу» — boykisser-meow.mp3: рот на кадре открывается на два «мяу».",
            font=self.f_small, text_color=MUTED, justify="left", anchor="w", wraplength=306,
        ).pack(fill="x", pady=(0, 8))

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
            dev_row, values=["/dev/video10"], width=190, height=34, corner_radius=10,
            fg_color=CARD, border_color=LINE, button_color=CARD_HOVER, button_hover_color="#3a332d",
            dropdown_fg_color=PANEL, dropdown_hover_color=CARD_HOVER, dropdown_text_color=TEXT,
            text_color=TEXT, font=self.f, command=self._on_device_pick,
        )
        self.device_box.pack(side="left", fill="x", expand=True)
        self.device_box.set(self.settings.device or "/dev/video10")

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

        ctk.CTkLabel(
            inner, text="Модуль v4l2loopback не найден", font=self.f_h, text_color=WARN, anchor="w",
        ).pack(fill="x")
        ctk.CTkLabel(
            inner,
            text="Без него система не увидит виртуальную камеру. Установи пакет и загрузи модуль:",
            font=self.f_small, text_color=MUTED, justify="left", anchor="w", wraplength=280,
        ).pack(fill="x", pady=(4, 8))

        code = ctk.CTkLabel(
            inner,
            text=(
                "sudo pacman -S --needed \\\n  v4l2loopback-dkms\n"
                "sudo modprobe v4l2loopback \\\n  video_nr=10 card_label=FurryCam \\\n  exclusive_caps=1"
            ),
            font=self.f_mono, text_color=TEXT, justify="left", anchor="w", wraplength=290,
        )
        code.pack(fill="x", pady=(0, 10))

        btn_row = ctk.CTkFrame(inner, fg_color="transparent")
        btn_row.pack(fill="x")
        self.copy_btn = ctk.CTkButton(
            btn_row, text="Скопировать", height=32, corner_radius=9,
            fg_color=PANEL, hover_color=CARD_HOVER, text_color=TEXT, font=self.f,
            command=self._copy_setup_commands,
        )
        self.copy_btn.pack(side="left", fill="x", expand=True)
        self.install_btn = ctk.CTkButton(
            btn_row, text="Установить", height=32, corner_radius=9,
            fg_color=ACCENT, hover_color=ACCENT_HOVER, text_color="#161311", font=self.f_btn,
            command=self._install_module,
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
        self._devices = loopback_devices()
        if self._devices:
            paths = [p for p, _ in self._devices]
            self.setup_box.pack_forget()
            self.device_box.configure(values=paths)
            if self.settings.device not in paths:
                self.settings.device = paths[0]
            self.device_box.set(self.settings.device)
            listing = ", ".join(f"{p} ({name})" for p, name in self._devices)
            self.cam_note.configure(text=f"Найдено: {listing}. Камера видна другим приложениям.")
        else:
            self.device_box.configure(values=["/dev/video10"])
            self.device_box.set(self.settings.device or "/dev/video10")
            self.cam_note.configure(text="Модуль v4l2loopback не загружен, поэтому система пока не видит виртуальную камеру.")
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
            border_color=LINE if streaming else LINE,
        )

    def _update_status_row(self) -> None:
        if self.engine.is_streaming:
            device = self.engine.stream_device
            self.cam_dot.configure(text_color=GOOD)
            self.cam_status.configure(text=f"LIVE · {device} · 640x480 · 30 fps", text_color=TEXT)
        elif self._install_running:
            self.cam_dot.configure(text_color=WARN)
            self.cam_status.configure(text="Устанавливаю модуль v4l2loopback…", text_color=MUTED)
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
            self._toast("ffmpeg остановился", WARN)
            messagebox.showerror(
                "FurryCam",
                f"ffmpeg не смог отдавать кадры на {device}:\n\n{problem}",
                parent=self,
            )
        else:
            self._update_status_row()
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
            if candidate.is_dir() and not str(candidate).startswith(("/tmp", "/run/user")):
                initial = candidate
        if initial is None:
            for name in ("Изображения", "Pictures"):
                candidate = Path.home() / name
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
        self.settings.device = value.strip()
        self._schedule_save()

    def _update_mic_ui(self) -> None:
        if self.mic.running:
            self.mic_dot.configure(text_color=GOOD)
            self.mic_status.configure(text=f"LIVE · {MIC_LABEL} · 44.1 kHz", text_color=TEXT)
            self.mic_toggle.configure(
                text="Остановить микрофон", fg_color=CARD_ACTIVE, hover_color=CARD_HOVER,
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
        try:
            self.mic.start()
        except Exception as exc:
            messagebox.showerror("FurryCam", str(exc), parent=self)
            return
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
                "Не удалось включить звук. Нужен один из плееров: paplay, pw-play, ffplay или mpv.",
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

        device = self.device_box.get().strip() or "/dev/video10"
        self.settings.device = device
        self._schedule_save()
        try:
            self.engine.start_virtual(device)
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
        commands = (
            "sudo pacman -S --needed v4l2loopback-dkms\n"
            "sudo modprobe v4l2loopback video_nr=10 card_label=FurryCam exclusive_caps=1"
        )
        try:
            self.clipboard_clear()
            self.clipboard_append(commands)
            self.update_idletasks()
        except Exception:
            pass
        self._toast("Команды скопированы в буфер обмена")

    def _install_module(self) -> None:
        if self._install_running:
            return
        confirmed = messagebox.askyesno(
            "FurryCam",
            "Установить пакет v4l2loopback-dkms и загрузить модуль v4l2loopback?\n\n"
            "Понадобится пароль администратора: откроется системное окно pkexec.",
            parent=self,
        )
        if not confirmed:
            return

        pkexec = shutil.which("pkexec") or "/usr/bin/pkexec"
        if not os.path.exists(pkexec):
            self._copy_setup_commands()
            messagebox.showinfo(
                "FurryCam",
                "pkexec не найден. Команды скопированы в буфер обмена, выполни их в терминале.",
                parent=self,
            )
            return

        script = (
            "/usr/bin/pacman -S --needed --noconfirm v4l2loopback-dkms && "
            "/usr/sbin/modprobe v4l2loopback video_nr=10 card_label=FurryCam exclusive_caps=1"
        )
        self._install_running = True
        self.install_btn.configure(text="Установка…", state="disabled")
        self._update_status_row()

        def worker() -> None:
            try:
                res = subprocess.run(
                    [pkexec, "/bin/bash", "-c", script],
                    capture_output=True, text=True, timeout=300,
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
        self.install_btn.configure(text="Установить", state="normal")
        if ok:
            self._refresh_devices()
            if self._devices:
                paths = ", ".join(p for p, _ in self._devices)
                self.cam_note.configure(text=f"Модуль загружен. Виртуальная камера: {paths}.")
                self._toast("Модуль v4l2loopback готов")
            else:
                self.cam_note.configure(text="Команда выполнилась, но устройство не появилось. Поможет перезагрузка.")
                self._toast("Устройство не появилось", WARN)
        else:
            self.cam_note.configure(text="Не удалось установить модуль v4l2loopback.")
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
            except OSError:
                pass
        save_settings(self.settings)
        self.mic.stop()
        self.engine.shutdown()
        self.destroy()


def main() -> int:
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
