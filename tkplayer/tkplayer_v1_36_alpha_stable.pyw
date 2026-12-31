"""tkplayer 1.36 alpha stable: moving wallpaper with synced lyrics for Windows.
Plays along with Spotify, iTunes and SoundCloud in a web browser.

Install:  py -m pip install pillow winrt-runtime winrt-Windows.Foundation winrt-Windows.Foundation.Collections winrt-Windows.Media.Control winrt-Windows.Storage.Streams numpy PyAudioWPatch pywin32
Run:      double-click tkplayer_v1_36_alpha_stable.pyw  (behind desktop icons)
          py tkplayer_v1_36_alpha_stable.pyw --window    (normal window, for testing)
Keys:     Space pauses, Left / Right skip songs (click the empty desktop first).
Quit:     click the empty desktop, then press Alt+F4.
Gear:     themes, TV mode, word by word, live wallpaper (off = normal window) and bar lock.
Errors:   see tkplayer.log in the same folder.
"""
import asyncio, base64, colorsys, ctypes, hashlib, io, json, math, os, random, re, secrets
import concurrent.futures, functools, http.client, importlib.metadata, traceback, signal, struct, subprocess, sys, threading, time, unicodedata, webbrowser
from http.server import BaseHTTPRequestHandler, HTTPServer
# ---------------- requirements: checked before anything that needs them ----------------
REQUIREMENTS = ["pillow", "winrt-runtime", "winrt-Windows.Foundation",
                "winrt-Windows.Foundation.Collections", "winrt-Windows.Media.Control",
                "winrt-Windows.Storage.Streams", "numpy", "PyAudioWPatch", "pywin32"]


def missing_requirements():
    importlib.invalidate_caches()  # so just-installed ones are seen
    missing = []
    for name in REQUIREMENTS:
        try:
            importlib.metadata.version(name)
        except importlib.metadata.PackageNotFoundError:
            missing.append(name)
    return missing


def check_requirements():
    missing = missing_requirements()
    if not missing:
        if sys.stdout is not None and "--child" not in sys.argv:
            print("all requirements satisfied")
        return
    script = os.path.abspath(__file__)
    python = os.path.join(os.path.dirname(sys.executable), "python.exe")
    if not os.path.exists(python):
        python = sys.executable
    if sys.stdout is None:  # double-clicked: open a window to show the install
        subprocess.Popen([python, script] + [a for a in sys.argv[1:] if a != "--child"],
                         creationflags=0x10)  # 0x10: new console
        sys.exit()
    print("Missing:", ", ".join(missing))
    print("Installing, this can take a few minutes...")
    failed = subprocess.call([python, "-m", "pip", "install"] + missing)
    if failed or missing_requirements():
        print("\nCouldn't install everything. Check your internet and the messages above.")
        try:
            input("Press Enter to close.")
        except (EOFError, RuntimeError):
            pass
        sys.exit(1)
    print("\nall requirements satisfied")
    # start again, so Python picks up what was just installed
    sys.exit(subprocess.call([python, script] + sys.argv[1:]))


if __name__ == "__main__":
    check_requirements()

import tkinter as tk
import urllib.error, urllib.parse, urllib.request
from ctypes import wintypes
from ctypes import wintypes as wt
from datetime import datetime, timezone

import numpy as np
import pyaudiowpatch as pyaudio
from PIL import Image, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageTk
from winrt.windows.media.control import (
    GlobalSystemMediaTransportControlsSessionManager as Manager)
from winrt.windows.storage.streams import DataReader

# (background, top band, text)
THEMES = [((255, 214, 40), (255, 122, 20), (120, 30, 10)),
          ((255, 134, 24), (255, 208, 36), (255, 250, 225)),
          ((232, 236, 180), (240, 205, 40), (40, 20, 200)),
          ((255, 232, 90), (255, 150, 30), (200, 40, 20))]


def lum(c):
    return 0.299 * c[0] + 0.587 * c[1] + 0.114 * c[2]


color_cache = {}
size_cache = {}


def sized_cover(cover, side):
    """The cover at one size, resized once instead of on every frame."""
    old = size_cache.get(side)
    if not old or old[0] is not cover:
        old = size_cache[side] = (cover, cover.resize((side, side), Image.BICUBIC))
    return old[1]


def cover_colors(cover):
    if color_cache.get("cover") is not cover:
        color_cache.update(cover=cover, colors=find_colors(cover))
    return color_cache["colors"]


def find_colors(cover):
    """Four main colors of the cover, favoring the common and vivid ones."""
    q = cover.resize((64, 64)).quantize(8)
    pal = q.getpalette()
    found = [(n * (40 + max(c) - min(c)), c) for n, i in q.getcolors()
             for c in [tuple(pal[i * 3:i * 3 + 3])]]
    picked = []
    for _, c in sorted(found, reverse=True):
        if all(sum(abs(a - b) for a, b in zip(c, o)) > 60 for o in picked):
            picked.append(c)
    base = list(picked)
    k = 0
    while len(picked) < 4:  # plain covers: add lighter and darker shades
        c = base[k % len(base)]
        f = 0.55 if k % 2 else 1.5
        picked.append(tuple(min(255, int(v * f) + (0 if k % 2 else 30)) for v in c))
        k += 1
    return picked[:4]


def cover_themes(colors):
    themes = []
    for a, b in ((0, 1), (1, 0), (2, 3), (3, 2)):
        bg = colors[a]
        text = max(colors, key=lambda c: abs(lum(c) - lum(bg)))
        if abs(lum(text) - lum(bg)) < 100:  # keep words readable
            text = (20, 16, 20) if lum(bg) > 130 else (255, 252, 245)
        themes.append((bg, colors[b], text))
    return themes


async def read_cover(thumbnail):
    stream = await thumbnail.open_read_async()
    size = stream.size
    reader = DataReader(stream.get_input_stream_at(0))
    await reader.load_async(size)
    data = bytearray(size)
    reader.read_bytes(data)
    return Image.open(io.BytesIO(bytes(data))).convert("RGB")

state = {"title": "Play something", "lines": [],
         "pos": 0.0, "at": time.time(), "playing": False}


def sync(new):
    """Take a new position reading without letting the lyric clock jitter."""
    same = new.get("track", state.get("track")) == state.get("track")
    if same and time.time() < state.get("seek_hold", 0):
        expected = state["pos"] + (new["at"] - state["at"] if state["playing"] else 0)
        if abs(new["pos"] - expected) > 1.5:  # Spotify hasn't caught up with the scrub
            new = {k: v for k, v in new.items() if k not in ("pos", "at")}
            state.update(new)
            return
    if same and new["playing"] and state["playing"]:
        expected = state["pos"] + new["at"] - state["at"]
        drift = new["pos"] - expected
        if abs(drift) < 0.75:  # small wobble: ease toward it. Bigger means a seek.
            new = dict(new, pos=expected + drift * 0.2)
    state.update(new)


def plain_name(text):
    return re.sub(r"\(.*?\)|\[.*?\]| - .*$", "", text or "").strip().lower()


def best_first(items, artist, title, duration):
    """Right song, then right artist, then the closest length."""
    def score(item):
        gap = abs((item.get("duration") or 0) - duration) if duration else 0
        return (plain_name(item.get("trackName")) != plain_name(title),
                artist.lower() not in (item.get("artistName") or "").lower(),
                gap)
    return sorted(items, key=score)


def append_log(name, text):
    """Add a timed line. Past 1 MB the file is kept as name.old and restarted."""
    path = os.path.join(HERE, name)
    try:
        if os.path.getsize(path) > 1_000_000:
            os.replace(path, path + ".old")
    except OSError:
        pass
    try:
        with open(path, "a", encoding="utf-8") as f:
            f.write(time.strftime("%H:%M:%S ") + text + "\n")
    except OSError:
        pass


def sync_log(text):
    """Timing notes for troubleshooting, saved next to the program."""
    append_log("sync_log.txt", text)


def fetch_lyrics(artist, title, duration=0):
    query = urllib.parse.urlencode({"artist_name": artist, "track_name": title})
    req = urllib.request.Request("https://lrclib.net/api/search?" + query,
                                 headers={"User-Agent": "tkplayer/1.36"})
    with urllib.request.urlopen(req, timeout=10) as r:
        items = [item for item in json.load(r) if item.get("syncedLyrics")]
        for item in best_first(items, artist, title, duration):
            synced = item.get("syncedLyrics")
            if synced:
                found = re.findall(r"\[(\d+):(\d+(?:\.\d+)?)\](.*)", synced)
                sync_log(f"lyrics chosen: {item.get('trackName')} by {item.get('artistName')}, "
                         f"{item.get('duration')}s long (song is {duration:.0f}s)")
                return [(int(m) * 60 + float(s), t.strip()) for m, s, t in found]
    return []


VERSION = "1.36 alpha stable"
HERE = os.path.dirname(os.path.abspath(__file__))
ID_FILE = os.path.join(HERE, "spotify_client_id.txt")
TOKEN_FILE = os.path.join(HERE, "spotify_token.json")
CACHE_FILE = os.path.join(HERE, "lyrics_cache_v3.json")
REDIRECT = "http://127.0.0.1:8888/callback"
spotify = {"id": "", "token": {}, "wait_until": 0.0}


def read_json(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def write_json(path, data):
    """Write a temporary file first, so a crash can't leave half a file."""
    temp = f"{path}.{threading.get_ident()}.tmp"
    with open(temp, "w", encoding="utf-8") as f:
        json.dump(data, f)
    for _ in range(20):
        try:
            os.replace(temp, path)
            return
        except PermissionError:  # Windows: someone is reading it right now
            time.sleep(0.01)
    os.replace(temp, path)


def get_token(fields):
    body = urllib.parse.urlencode(dict(fields, client_id=spotify["id"])).encode()
    with urllib.request.urlopen("https://accounts.spotify.com/api/token", body, timeout=10) as r:
        new = json.load(r)
    new.setdefault("refresh_token", spotify["token"].get("refresh_token"))
    new["expires"] = time.time() + new["expires_in"] - 60
    spotify["token"] = new
    write_json(TOKEN_FILE, new)


def login():
    """One-time browser sign-in (PKCE, so no client secret is needed)."""
    verifier = secrets.token_urlsafe(64)
    digest = hashlib.sha256(verifier.encode()).digest()
    check = secrets.token_urlsafe(16)
    got = {}

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            q = dict(urllib.parse.parse_qsl(urllib.parse.urlparse(self.path).query))
            if q.get("state") == check:
                got.update(q)
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b"Done. You can close this tab.")

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 8888), Handler)
    server.timeout = 5
    webbrowser.open("https://accounts.spotify.com/authorize?" + urllib.parse.urlencode({
        "client_id": spotify["id"], "response_type": "code", "redirect_uri": REDIRECT,
        "scope": "user-read-currently-playing user-read-playback-state user-modify-playback-state",
        "state": check,
        "code_challenge_method": "S256",
        "code_challenge": base64.urlsafe_b64encode(digest).decode().rstrip("=")}))
    deadline = time.time() + 180
    while not got and time.time() < deadline:
        server.handle_request()
    server.server_close()
    if "code" in got:
        get_token({"grant_type": "authorization_code", "code": got["code"],
                   "redirect_uri": REDIRECT, "code_verifier": verifier})
        print("Spotify connected.")


def ask_for_id():
    """Ask for the Client ID once; Enter skips to offline mode."""
    if sys.stdin is None:  # double-clicked: no terminal, so ask in a box
        from tkinter import simpledialog
        answer = simpledialog.askstring(
            "Lyrics", "Paste your Spotify Client ID (or Cancel for offline mode):")
        answer = (answer or "").strip().strip("\"'")
        if not re.fullmatch(r"[0-9a-fA-F]{32}", answer):
            return ""
        with open(ID_FILE, "w", encoding="utf-8") as f:
            f.write(answer)
        return answer
    while True:
        try:
            answer = input("Paste your Spotify Client ID (or press Enter for offline mode): ")
        except (EOFError, RuntimeError):
            return ""
        answer = answer.strip().strip("\"'")
        if not answer:
            return ""
        if re.fullmatch(r"[0-9a-fA-F]{32}", answer):
            with open(ID_FILE, "w", encoding="utf-8") as f:
                f.write(answer)
            return answer
        print("That doesn't look like a Client ID (32 letters and numbers). Try again.")


def start_spotify():
    try:
        with open(ID_FILE, encoding="utf-8-sig") as f:
            spotify["id"] = f.read().strip()
    except OSError:
        spotify["id"] = ask_for_id()
    if not spotify["id"]:
        print("Offline mode: using Windows media info.")
        return
    spotify["token"] = read_json(TOKEN_FILE)
    if (not spotify["token"].get("refresh_token")
            or "user-modify-playback-state" not in spotify["token"].get("scope", "")):
        def run():
            try:
                login()
            except Exception as e:
                print("Spotify sign-in failed:", e)
        threading.Thread(target=run, daemon=True).start()


def api_now():
    """What Spotify says is playing, or None to fall back to Windows."""
    token = spotify["token"]
    if not token.get("refresh_token") or time.time() < spotify["wait_until"]:
        return None
    try:
        if time.time() > token.get("expires", 0):
            get_token({"grant_type": "refresh_token", "refresh_token": token["refresh_token"]})
        req = urllib.request.Request(
            "https://api.spotify.com/v1/me/player/currently-playing",
            headers={"Authorization": "Bearer " + spotify["token"]["access_token"]})
        sent = time.time()
        with urllib.request.urlopen(req, timeout=4) as r:
            data = json.load(r) if r.status == 200 else None
        if not data or not data.get("item") or not data["item"].get("artists"):
            return None
        if data.get("progress_ms") is None:  # no position: ask Windows instead
            return None
        item = data["item"]
        lag = (time.time() - sent) / 2 if data["is_playing"] else 0
        images = item.get("album", {}).get("images") or [{}]
        return {"duration": item.get("duration_ms", 0) / 1000,
                "track": (item["artists"][0]["name"], item["name"]),
                "pos": data["progress_ms"] / 1000 + lag, "at": time.time(),
                "playing": data["is_playing"], "art": images[0].get("url")}
    except urllib.error.HTTPError as e:
        if e.code == 400 and time.time() > token.get("expires", 0):
            print("Spotify sign-in expired, signing in again.")
            spotify["token"] = {}
            threading.Thread(target=login, daemon=True).start()
            return None
        wait = int(e.headers.get("Retry-After", 30))
        print("Spotify API error", e.code, "- using Windows for a bit")
        spotify["wait_until"] = time.time() + wait
    except (OSError, ValueError, KeyError, TypeError, http.client.HTTPException):
        spotify["wait_until"] = time.time() + 10  # offline: retry shortly


def download_image(url):
    with urllib.request.urlopen(url, timeout=6) as r:
        return Image.open(io.BytesIO(r.read())).convert("RGB")


def lyric_guesses(track, source):
    """Ways to read (artist, title). Uploads are often named "Artist - Song"."""
    artist, title = track
    if source != "web":
        return [track]
    title = re.sub(r"(?i)\s*[\(\[][^)\]]*(official|video|audio|lyrics|prod|free)[^)\]]*[\)\]]", "", title)
    parts = re.split(r"\s+[-\u2013\u2014]\s+", title, maxsplit=1)
    artist = re.sub(r"(?i)\s*-\s*topic$|\s*vevo$", "", artist)
    split = [(parts[0], parts[1])] if len(parts) == 2 else []
    return split + [(artist, title)]


def load(track):
    try:
        name = " | ".join(track)
        cache = read_json(CACHE_FILE)
        lines = cache.get(name)
        if not lines:
            for artist, title in lyric_guesses(track, state.get("source")):
                lines = fetch_lyrics(artist, title, state.get("duration", 0))
                if lines:
                    break
            if lines:
                cache = read_json(CACHE_FILE)
                cache[name] = lines
                write_json(CACHE_FILE, cache)
    except Exception as e:
        print("Lyrics lookup failed:", e)
        lines = []
    if state.get("track") == track:
        state["lines"] = [(start, space_out(text)) for start, text in lines]


# ---------------- players: Spotify, iTunes, SoundCloud on the web ----------------
BROWSERS = ("chrome", "msedge", "firefox", "brave", "opera", "vivaldi",
            "308046b0af4a39cb")  # the last one is how Firefox names itself
itunes_thread = {"pool": None, "missing": False, "clock": None, "art": None}


def session_kind(app_id):
    """Which player a Windows media session belongs to, or None."""
    app_id = app_id.lower()
    if "spotify" in app_id:
        return "windows"
    if "applemusic" in app_id:  # the newer Apple Music app
        return "apple"
    if any(name in app_id for name in BROWSERS):
        return "web"


def itunes_open():
    """Only talk to iTunes if it is already open, so we never launch it."""
    return bool(ctypes.windll.user32.FindWindowW("iTunes", None))


def with_itunes(work):
    """Run work(app) on the one thread that talks to iTunes. None if unavailable."""
    if itunes_thread["missing"] or not itunes_open():
        return None
    try:
        import pythoncom
        import win32com.client.dynamic
    except ImportError:
        itunes_thread["missing"] = True
        _log("For iTunes support run:  py -m pip install pywin32")
        return None
    if not itunes_thread["pool"]:
        itunes_thread["pool"] = concurrent.futures.ThreadPoolExecutor(
            1, initializer=pythoncom.CoInitialize)

    def run():  # let go of iTunes right after, so it can still close normally
        return work(win32com.client.dynamic.Dispatch("iTunes.Application"))
    try:
        return itunes_thread["pool"].submit(run).result(timeout=4)
    except Exception as e:
        print("iTunes didn't answer:", e)


def itunes_position(track, whole, playing):
    """Older iTunes only reports whole seconds, so fill in between them."""
    now, old = time.time(), itunes_thread["clock"]
    pos = whole + (0.5 if playing else 0.0)
    if old and old[0] == track:
        expected = old[1] + (now - old[2] if old[3] else 0)
        if -1.5 < expected - whole < 2.5:
            pos = min(max(expected, whole), whole + 0.99)
    itunes_thread["clock"] = (track, pos, now, playing)
    return pos


def itunes_cover(track, song):
    """Save the artwork once per song and return the file's path."""
    old = itunes_thread["art"]
    if old and old[0] == track:
        return old[1]
    path = None
    try:
        if song.Artwork.Count:
            path = os.path.join(HERE, "itunes_cover.img")
            song.Artwork.Item(1).SaveArtworkToFile(path)
    except Exception as e:
        print("iTunes artwork failed:", e)
        path = None
    itunes_thread["art"] = (track, path)
    return path


def itunes_now():
    def read(app):
        song = app.CurrentTrack
        if song is None:
            return None
        track = (song.Artist or "", song.Name or "")
        playing = app.PlayerState != 0
        try:
            pos = app.PlayerPositionMS / 1000
        except Exception:
            pos = itunes_position(track, app.PlayerPosition, playing)
        return {"track": track, "pos": pos, "at": time.time(), "playing": playing,
                "duration": song.Duration, "art": itunes_cover(track, song)}
    return with_itunes(read)


# browsers that give no timeline: count the time ourselves
web_clock = {}


def stopwatch(track, playing):
    now = time.time()
    if web_clock.get("track") != track:
        web_clock.update(track=track, pos=0.0, at=now, playing=playing)
    if web_clock["playing"]:
        web_clock["pos"] += now - web_clock["at"]
    web_clock.update(at=now, playing=playing)
    return web_clock["pos"]


async def windows_now(manager):
    """What Windows says Spotify and the browsers are playing."""
    found = {}
    for s in manager.get_sessions():
        try:
            kind = session_kind(s.source_app_user_model_id)
            if not kind or (kind in found and found[kind]["playing"]):
                continue
            info = await s.try_get_media_properties_async()
            if not info.title:
                continue
            line = s.get_timeline_properties()
            playing = int(s.get_playback_info().playback_status) == 4
            pos = line.position.total_seconds()
            duration = line.end_time.total_seconds()
            artist = info.artist
            if kind == "apple":  # it sends "Artist \u2014 Album"
                artist = artist.split(" \u2014 ")[0]
            track = (artist, info.title)
            if kind == "web" and duration <= 0:
                pos = stopwatch(track, playing)
            elif playing:  # Windows updates position only now and then
                pos += (datetime.now(timezone.utc) - line.last_updated_time).total_seconds()
            found[kind] = {"track": track, "pos": pos, "at": time.time(), "playing": playing,
                           "duration": duration, "art": info.thumbnail}
        except Exception as e:
            print("Media read failed:", e)
    return found


def choose_player(found, current):
    """Stay with what's playing; else whatever starts; else stay put while paused."""
    order = ["spotify", "windows", "itunes", "apple", "web"]
    playing = [kind for kind in order if kind in found and found[kind]["playing"]]
    if current in playing:
        return current
    if playing:
        return playing[0]
    if current in found:
        return current
    return next((kind for kind in order if kind in found), None)


async def cover_from(art):
    if not art:
        return None
    try:
        if not isinstance(art, str):  # a picture from Windows
            return await read_cover(art)
        if art.startswith("http"):
            return await asyncio.to_thread(download_image, art)
        with Image.open(art) as picture:  # the file iTunes saved
            return picture.convert("RGB")
    except Exception as e:
        print("Cover read failed:", e)


async def watch():
    manager = await Manager.request_async()
    api, asked = None, 0.0
    client = chosen_client()
    wanted = {"youtube": ("web",), "soundcloud": ("web",), "itunes": ("itunes", "apple"),
              "spotify": ("spotify", "windows")}.get(client)
    while True:
        try:
            if client in (None, "spotify") and time.time() - asked >= 1.5:  # not too often
                api = await asyncio.to_thread(api_now)
                asked = time.time()
            found = await windows_now(manager)
            if api:
                found.pop("windows", None)  # Spotify itself knows better
                found["spotify"] = dict(api)
            song = (await asyncio.to_thread(itunes_now)
                    if client in (None, "itunes") else None)
            if song:
                found["itunes"] = song
            if wanted:
                found = {kind: found[kind] for kind in found if kind in wanted}
            source = choose_player(found, state.get("source"))
            if source:
                reading = found[source]
                track, art = reading.pop("track"), reading.pop("art")
                changed = track != state.get("track") or source != state.get("source")
                state["source"] = source
                if changed:
                    state["seek_hold"] = 0
                    state.update(reading)
                    cover = await cover_from(art)
                    state.update(cover=cover, track=track, lines=[],
                                 title=f"{track[1]} · {track[0]}")
                    threading.Thread(target=load, args=(track,), daemon=True).start()
                    song_font["file"] = None
                    threading.Thread(target=pick_font, args=(track,), daemon=True).start()
                else:
                    sync(reading)
                    if not state.get("cover"):  # some players send it late
                        state["cover"] = await cover_from(art)
            elif state.get("playing"):  # the player was closed
                state.update(pos=state["pos"] + time.time() - state["at"],
                             at=time.time(), playing=False)
        except Exception as e:
            print("Player read failed:", e)
        await asyncio.sleep(0.5)


# The next two functions come from wallpaper_host.py in
# HIDORAKAI002/spotify-wallpaper-sync (MIT license, printed further down).
def _find_desktop_layer() -> tuple[int, int]:
    """
    Universal Windows 10 + Windows 11 (23H2 / 24H2 / 25H2 RaisedDesktop) resolver.
    Returns (parent_hwnd, insert_after_hwnd). Never returns an unverified bare Progman.
    """
    progman = user32.FindWindowW("Progman", "Program Manager")
    if not progman:
        progman = user32.FindWindowW("Progman", None)
    if not progman:
        return 0, 0

    shell_in_prog = user32.FindWindowExW(progman, 0, "SHELLDLL_DefView", None)
    workerw_in_prog = user32.FindWindowExW(progman, 0, "WorkerW", None)
    if not (shell_in_prog and workerw_in_prog):
        res = ctypes.c_ulonglong(0)
        user32.SendMessageTimeoutW(progman, 0x052C, 0xD, 0x1, 0x0, 1000, ctypes.byref(res))
        user32.SendMessageTimeoutW(progman, 0x052C, 0x0, 0x0, 0x0, 1000, ctypes.byref(res))
        time.sleep(0.15)
        shell_in_prog = user32.FindWindowExW(progman, 0, "SHELLDLL_DefView", None)
        workerw_in_prog = user32.FindWindowExW(progman, 0, "WorkerW", None)

    # Windows 11 24H2/25H2 RaisedDesktop: parent directly to Progman right after SHELLDLL_DefView
    # so the child sits between desktop icons (z=0) and WorkerW background, inside WS_CLIPCHILDREN Progman.
    if shell_in_prog and workerw_in_prog:
        _log(f"Win11 RaisedDesktop detected: progman={hex(progman)} shell={hex(shell_in_prog)} workerw={hex(workerw_in_prog)}")
        return progman, shell_in_prog
    if shell_in_prog:
        _log(f"Progman+Shell layout: progman={hex(progman)} shell={hex(shell_in_prog)}")
        return progman, shell_in_prog

    # Classic Windows 10 / Win11 23H2 layout: top-level WorkerW sibling behind SHELLDLL_DefView
    workerw = [0]

    @ctypes.WINFUNCTYPE(wt.BOOL, wt.HWND, wt.LPARAM)
    def enum_cb(top_hwnd, _lparam):
        shell = user32.FindWindowExW(top_hwnd, 0, "SHELLDLL_DefView", None)
        if shell:
            w = user32.FindWindowExW(0, top_hwnd, "WorkerW", None)
            if w:
                workerw[0] = w
        return True

    user32.EnumWindows(enum_cb, 0)
    if workerw[0]:
        _log(f"Classic WorkerW layout detected: workerw={hex(workerw[0])}")
        return workerw[0], 0

    _log("ERROR: Desktop layer (SHELLDLL_DefView/WorkerW) not ready.")
    return 0, 0


def repo_attach(root):
    """Their attach steps, for the Tk window. True if it worked."""
    global user32
    H, I, U = wt.HWND, ctypes.c_int, wt.UINT
    user32 = ctypes.WinDLL("user32")  # a private copy, so these types stay here
    for name, result, args in (
            ("FindWindowW", H, [wt.LPCWSTR, wt.LPCWSTR]),
            ("FindWindowExW", H, [H, H, wt.LPCWSTR, wt.LPCWSTR]),
            ("SendMessageTimeoutW", wt.LPARAM,
             [H, U, wt.WPARAM, wt.LPARAM, U, U, ctypes.POINTER(ctypes.c_ulonglong)]),
            ("GetParent", H, [H]), ("GetAncestor", H, [H, U]), ("SetParent", H, [H, H]),
            ("GetWindowLongW", ctypes.c_long, [H, I]),
            ("SetWindowLongW", ctypes.c_long, [H, I, ctypes.c_long]),
            ("SetWindowPos", wt.BOOL, [H, H, I, I, I, I, U]),
            ("SetLayeredWindowAttributes", wt.BOOL, [H, wt.DWORD, wt.BYTE, wt.DWORD]),
            ("GetWindowRect", wt.BOOL, [H, ctypes.POINTER(wt.RECT)]),
            ("ShowWindow", wt.BOOL, [H, I]), ("GetWindow", H, [H, U]),
            ("IsWindowVisible", wt.BOOL, [H]), ("GetClassNameW", I, [H, wt.LPWSTR, I])):
        function = getattr(user32, name)
        function.restype, function.argtypes = result, args

    root.update()
    hwnd = user32.GetParent(root.winfo_id())
    w, h = root.winfo_screenwidth(), root.winfo_screenheight()
    parent, insert_after = _find_desktop_layer()
    if not parent:
        return False

    rect = wt.RECT()
    x = y = 0
    if user32.GetWindowRect(parent, ctypes.byref(rect)):
        x, y = -rect.left, -rect.top

    user32.ShowWindow(hwnd, 0)  # hide while changing it
    # no borders, no taskbar button, never takes focus
    style = user32.GetWindowLongW(hwnd, -16) & ~(0x00C00000 | 0x00040000 | 0x00800000 |
                                                 0x20000000 | 0x01000000 | 0x00010000 | 0x00080000)
    user32.SetWindowLongW(hwnd, -16, style)
    extra = (user32.GetWindowLongW(hwnd, -20) | 0x80 | 0x08000000) & ~(0x40000 | 0x8 | 0x100 | 0x1)
    user32.SetWindowLongW(hwnd, -20, extra)
    user32.SetWindowPos(hwnd, 0, 0, 0, w, h, 0x4 | 0x10 | 0x20 | 0x80)

    # Not in their code: the newest Windows 11 desktop only shows a plain (non
    # browser) window if it is "layered" and opaque before it moves in.
    if insert_after:
        user32.SetWindowLongW(hwnd, -20, user32.GetWindowLongW(hwnd, -20) | 0x80000)
        user32.SetLayeredWindowAttributes(hwnd, 0, 255, 2)

    # a popup has to become a child window before it is moved
    child = (user32.GetWindowLongW(hwnd, -16) & ~0x80000000) | 0x40000000 | 0x04000000
    user32.SetWindowLongW(hwnd, -16, child)

    previous = user32.SetParent(hwnd, parent)
    if not previous or user32.GetAncestor(hwnd, 1) != parent:
        _log("SetParent failed; showing as a window.")
        user32.ShowWindow(hwnd, 5)
        return False

    flags = 0x20 | 0x40 | 0x10 | (0 if insert_after else 0x4)
    user32.SetWindowPos(hwnd, insert_after, x, y, w, h, flags)
    user32.ShowWindow(hwnd, 5)
    time.sleep(0.15)
    user32.SetWindowPos(hwnd, insert_after, x, y, w, h, flags)
    _log("Attached successfully.")
    if insert_after:
        desktop.update(user32=user32, window=hwnd, parent=parent, icons=insert_after)
        keep_in_place()
        report_desktop()
    return True


desktop = {}


def keep_in_place():
    """Icons on top, then the player, then Windows' own wallpaper layer."""
    if not desktop:
        return
    u, stay = desktop["user32"], 0x1 | 0x2 | 0x10  # don't move, resize or focus
    u.SetWindowPos(desktop["window"], desktop["icons"], 0, 0, 0, 0, stay)
    wallpaper = u.FindWindowExW(desktop["parent"], None, "WorkerW", None)
    if wallpaper:
        u.SetWindowPos(wallpaper, 1, 0, 0, 0, 0, stay)  # 1: bottom


def report_desktop():
    """What is stacked inside the desktop, top first, for troubleshooting."""
    if not desktop:
        return
    u = desktop["user32"]
    item = u.GetWindow(desktop["parent"], 5)  # first child
    for _ in range(12):
        if not item:
            break
        name, rect = ctypes.create_unicode_buffer(64), wt.RECT()
        u.GetClassNameW(item, name, 64)
        u.GetWindowRect(item, ctypes.byref(rect))
        _log(f"  layer {name.value}{' <- TK Player' if item == desktop['window'] else ''}: "
             f"visible={bool(u.IsWindowVisible(item))} "
             f"size={rect.right - rect.left}x{rect.bottom - rect.top} "
             f"extra=0x{u.GetWindowLongW(item, -20) & 0xFFFFFFFF:08x}")
        item = u.GetWindow(item, 2)  # next one down


def original_attach(root):
    u = ctypes.windll.user32
    u.FindWindowW.restype = u.FindWindowExW.restype = wintypes.HWND
    u.GetParent.restype = wintypes.HWND
    u.FindWindowExW.argtypes = [wintypes.HWND, wintypes.HWND,
                                wintypes.LPCWSTR, wintypes.LPCWSTR]
    u.SetParent.argtypes = [wintypes.HWND, wintypes.HWND]
    progman = u.FindWindowW("Progman", None)
    u.SendMessageTimeoutW(wintypes.HWND(progman), 0x052C, 0, 0, 0, 1000, None)
    worker = u.FindWindowExW(progman, None, "WorkerW", None)  # Windows 11 24H2+
    if not worker:  # older Windows
        top = u.FindWindowExW(None, None, "WorkerW", None)
        while top:
            if u.FindWindowExW(top, None, "SHELLDLL_DefView", None):
                worker = u.FindWindowExW(None, top, "WorkerW", None)
                break
            top = u.FindWindowExW(None, top, "WorkerW", None)
    if worker:
        u.SetParent(u.GetParent(root.winfo_id()), worker)
    else:
        print("Couldn't find the desktop layer; showing as a window.")


def attach_to_desktop(root):
    version = getattr(sys, "getwindowsversion", lambda: None)()
    _log(f"Windows build {getattr(version, 'build', '?')}")
    try:
        if repo_attach(root):
            return
    except Exception as e:
        _log(f"repository method failed: {e!r}")
    _log("Trying TK Player's original method.")
    original_attach(root)


def _log(message):
    print("Wallpaper:", message)
    append_log("wallpaper_log.txt", message)  # however the player was started


# ---------------- every language ----------------
# (first letter, last letter, Windows font) for writing that isn't plain Latin
SCRIPTS = [(0x0900, 0x0DFF, "Nirmala UI"), (0x0E00, 0x0EFF, "Leelawadee UI"),
           (0x0F00, 0x0FFF, "Microsoft Himalaya"), (0x1000, 0x109F, "Myanmar Text"),
           (0x1100, 0x11FF, "Malgun Gothic"), (0x1200, 0x139F, "Ebrima"),
           (0x1780, 0x17FF, "Leelawadee UI"), (0x1800, 0x18AF, "Mongolian Baiti"),
           (0x3040, 0x30FF, "Yu Gothic UI"), (0x3400, 0x9FFF, "Microsoft YaHei UI"),
           (0xAC00, 0xD7AF, "Malgun Gothic"), (0xF900, 0xFAFF, "Microsoft YaHei UI")]


def foreign(text):
    """True when the fancy fonts may not have these letters."""
    return any(ord(c) > 0x24F and unicodedata.category(c)[0] in "LM" for c in text)


def right_to_left(text):
    return any(unicodedata.bidirectional(c) in ("R", "AL") for c in text)


def joined(text):
    """Scripts whose letters connect or stack, so a word must stay whole."""
    return right_to_left(text) or any(
        0x0900 <= ord(c) <= 0x109F or 0x1780 <= ord(c) <= 0x18AF for c in text)


def windows_face(text):
    if any(0x3040 <= ord(c) <= 0x30FF for c in text):
        return "Yu Gothic UI"  # Japanese forms of the shared characters
    for c in text:
        for first, last, face in SCRIPTS:
            if first <= ord(c) <= last:
                return face
    return "Segoe UI"  # Cyrillic, Greek, Arabic, Hebrew, Vietnamese and more


@functools.lru_cache(maxsize=600)
def windows_text(text, face, px):
    """Let Windows draw the text: it joins and orders every script correctly.
    Returns the letters as a mask, plus their width."""
    gdi = ctypes.WinDLL("gdi32")
    H, V, I = wintypes.HANDLE, ctypes.c_void_p, ctypes.c_int
    gdi.CreateCompatibleDC.argtypes, gdi.CreateCompatibleDC.restype = [H], H
    gdi.CreateFontW.argtypes = [I] * 5 + [wintypes.DWORD] * 8 + [wintypes.LPCWSTR]
    gdi.CreateFontW.restype = H
    gdi.CreateDIBSection.argtypes = [H, V, ctypes.c_uint, ctypes.POINTER(V), H, wintypes.DWORD]
    gdi.CreateDIBSection.restype = H
    gdi.SelectObject.argtypes, gdi.SelectObject.restype = [H, H], H
    gdi.DeleteObject.argtypes = gdi.DeleteDC.argtypes = [H]
    gdi.GetTextExtentPoint32W.argtypes = [H, wintypes.LPCWSTR, I, V]
    gdi.TextOutW.argtypes = [H, I, I, wintypes.LPCWSTR, I]
    gdi.SetTextColor.argtypes = [H, wintypes.DWORD]
    gdi.SetBkMode.argtypes = [H, I]
    gdi.SetTextAlign.argtypes = [H, ctypes.c_uint]

    dc = gdi.CreateCompatibleDC(None)
    font = gdi.CreateFontW(-px, 0, 0, 0, 800, 0, 0, 0, 1, 0, 0, 4, 0, face)
    old_font = gdi.SelectObject(dc, font)
    count = len(text.encode("utf-16-le")) // 2
    size = wintypes.SIZE()
    gdi.GetTextExtentPoint32W(dc, text, count, ctypes.byref(size))
    pad = px // 4
    w, h = max(1, size.cx + pad * 2), max(1, int(max(size.cy, px) * 1.2))
    info = ctypes.create_string_buffer(
        struct.pack("<IiiHHIIiiII", 40, w, -h, 1, 32, 0, 0, 0, 0, 0, 0))
    bits = V()
    bitmap = gdi.CreateDIBSection(dc, info, 0, ctypes.byref(bits), None, 0)
    old_bitmap = gdi.SelectObject(dc, bitmap)
    gdi.SetTextColor(dc, 0xFFFFFF)
    gdi.SetBkMode(dc, 1)
    if right_to_left(text):
        gdi.SetTextAlign(dc, 256)
    gdi.TextOutW(dc, pad, 0, text, count)
    gdi.GdiFlush()
    mask = Image.frombytes("RGB", (w, h), ctypes.string_at(bits, w * h * 4),
                           "raw", "BGRX").getchannel("G")
    gdi.SelectObject(dc, old_bitmap)
    gdi.SelectObject(dc, old_font)
    gdi.DeleteObject(bitmap)
    gdi.DeleteObject(font)
    gdi.DeleteDC(dc)
    return mask, size.cx


class WindowsFont:
    """Stands in for a normal font when Windows has to do the drawing."""

    def __init__(self, face, px):
        self.face, self.px = face, max(1, int(px))

    def mask(self, text):
        return windows_text(text, self.face, self.px)[0]

    def getlength(self, text):
        return windows_text(text, self.face, self.px)[1]

    def getbbox(self, text):
        pad = self.px // 4
        l, t, r, b = self.mask(text).getbbox() or (pad, 0, pad + 1, 1)
        return l - pad, t, r - pad, b


def write(draw, at, text, font, fill, anchor=None):
    if not isinstance(font, WindowsFont):
        draw.text(at, text, font=font, fill=fill, anchor=anchor)
        return
    mask = font.mask(text)
    x, y = at[0] - font.px // 4, at[1] - (mask.height // 2 if anchor == "lm" else 0)
    draw.bitmap((int(x), int(y)), mask, fill=fill)


# ---------------- lettering that pops ----------------
CANDY = [(255, 214, 40), (255, 70, 170), (40, 220, 255), (150, 255, 80), (255, 140, 40)]


def vivid(color, word):
    """Swap plain white for a bright color. The same word always gets the same one."""
    if min(color) < 200:
        return color
    return CANDY[sum(map(ord, word.lower())) % len(CANDY)]


def black_letters():
    """Medieval and graffiti songs are lettered in plain black."""
    return song_font["file"] == GOTHIC or song_font["file"] in NINETIES_FONTS


# ---------------- Tay-K: "Stussy" gets its own font ----------------
STUSSY_FONT = os.path.join(HERE, "fonts", "StussyScript-Regular.ttf")
OTHER_FONTS = ("impact.ttf", "georgiaz.ttf", "bahnschrift.ttf", "comicbd.ttf",
               "trebucbi.ttf", "courbd.ttf", "timesbi.ttf", "ariblk.ttf")
logo_song = {"on": False}  # True while a Tay-K song is playing


def plain_word(word):
    plain = unicodedata.normalize("NFKD", word).lower()
    return "".join(c for c in plain if c.isalpha())


def is_stussy(word):
    return plain_word(word).startswith("stussy")


def is_logo_line(track, line):
    return (bool(re.search(r"(?i)\btay[\s-]?k\b", " ".join(track or ())))
            and any(is_stussy(word) for word in line.split()))


def logo_for(word, font, px):
    """"Stussy" lettered in its own font, black with a white edge. None for other words."""
    if not (logo_song["on"] and is_stussy(word)):
        return None
    try:
        wide, size = font.getlength(word), max(8, int(px * 0.95))
        own = ImageFont.truetype(STUSSY_FONT, size)
        if own.getlength(word) > wide * 1.15:  # keep to the room the word was given
            own = ImageFont.truetype(STUSSY_FONT, max(8, int(size * wide * 1.15 / own.getlength(word))))
    except OSError as e:
        print("Put StussyScript-Regular.ttf in the fonts folder:", e)
        return None
    edge = max(3, px // 14)
    l, t, r, b = own.getbbox(word)
    mask = Image.new("L", (int(r - l) + edge * 4, int(b - t) + edge * 4))
    ImageDraw.Draw(mask).text((edge * 2 - l, edge * 2 - t), word, font=own, fill=255)
    img = Image.new("RGBA", mask.size, (255, 255, 255, 0))
    img.paste((255, 255, 255, 255), (0, 0), mask.filter(ImageFilter.MaxFilter(edge * 2 + 1)))
    img.paste((0, 0, 0, 255), (0, 0), mask)
    img.info["logo"] = True
    return img


def plain_letters():
    """Songs whose lettering gets no colored boxes, underlines or highlights."""
    return black_letters() or song_font["file"] == TROPI


def custom_lettering():
    """True for songs with their own font, and for the "Stussy" line.
    Everything else uses the original lettering."""
    return bool(song_font["file"] or logo_song.get("line"))


def pop_art(word, font, px, color):
    """Glow, thick outline, a 3D drop and a shine from top to bottom.
    Returns the picture and the empty margin around the letters."""
    logo = logo_for(word, font, px)
    if logo:
        return logo, (logo.width - int(font.getlength(word))) // 2 if logo.width > font.getlength(word) else 0
    edge, depth = max(2, px // 18), max(2, px // 16)
    l, t, r, b = font.getbbox(word)
    pad = max(10, px // 3)
    size = (int(r - l) + pad * 2, int(b - t) + pad * 2)
    mask = Image.new("L", size)
    write(ImageDraw.Draw(mask), (pad - l, pad - t), word, font, 255)
    outline = mask.copy()
    for k in range(12):  # smear the letters in a circle to make the outline
        turn = k * math.pi / 6
        outline.paste(255, (round(math.cos(turn) * edge), round(math.sin(turn) * edge)), mask)
    light = 0.3 * color[0] + 0.59 * color[1] + 0.11 * color[2] > 105
    rim = (24, 8, 44) if light else (255, 255, 255)  # dark words get a white rim
    if song_font["file"] in NINETIES_FONTS:  # graffiti: heavier black letters
        weight, halo = max(1, px // 45), max(2, px // 35)
        mask = mask.filter(ImageFilter.MaxFilter(weight * 2 + 1))
        outline = mask.filter(ImageFilter.MaxFilter(halo * 2 + 1))
    if song_font["file"] == TROPI:  # white fill, black edge to show on light
        img = Image.new("RGBA", size, (0, 0, 0, 0))
        img.paste((0, 0, 0, 255), (0, 0), outline)
        img.paste((255, 255, 255, 255), (0, 0), mask)
        return img, pad
    if black_letters():  # plain black, white edge to show on dark
        img = Image.new("RGBA", size, (255, 255, 255, 0))
        img.paste((255, 255, 255, 255), (0, 0), outline)
        img.paste((0, 0, 0, 255), (0, 0), mask)
        return img, pad
    img = Image.new("RGBA", size, color + (0,))
    if not song_font["file"]:  # no soft glow behind the song fonts
        img.putalpha(outline.filter(ImageFilter.GaussianBlur(px / 9)).point(lambda v: int(v * 0.85)))
    solid = Image.new("RGBA", size, rim + (255,))
    for k in range(depth, -1, -1):
        under = Image.new("RGBA", size, rim + (0,))
        under.paste(solid, (k, k), outline)
        img.alpha_composite(under)
    top = tuple(int(c + (255 - c) * 0.75) for c in color)
    shade = Image.new("RGB", (1, size[1]))
    for y in range(size[1]):
        mix = min(1.0, max(0.0, (y - pad) / max(1, size[1] - pad * 2) * 1.4))
        shade.putpixel((0, y), tuple(int(a + (c - a) * mix) for a, c in zip(top, color)))
    face = shade.resize(size).convert("RGBA")
    face.putalpha(mask)
    img.alpha_composite(face)
    return img, pad


@functools.lru_cache(maxsize=96)
def pop_word(text, px, color):
    """A word for word by word mode, drawn once and reused on every frame."""
    return pop_art(text, load_font("seguibli.ttf", px, text), px, color)


def chop(match):
    """Chinese and Japanese have no spaces, so cut them into short pieces."""
    run = match.group()
    if re.search("[\u3040-\u30ff]", run):
        pattern = "(?:[\u30a0-\u30ff]+|[\u3400-\u9fff\uf900-\ufaff]+[\u3040-\u309f]{0,3}|[\u3040-\u309f]{1,4})"
    else:
        pattern = "[\u3400-\u9fff\uf900-\ufaff]{1,2}"
    pieces = re.findall(pattern + "[、。！？，]*", run)
    return " " + " ".join(pieces) + " "


def space_out(line):
    cjk = "[\u3040-\u30ff\u3400-\u9fff\uf900-\ufaff、。！？，]+"
    return " ".join(re.sub(cjk, chop, line).split())


# ---------------- song fonts: files in the "fonts" folder next to this program ----------------
GOTHIC = "UnifrakturCook-Bold.ttf"  # every Lil Peep and Yung Lean song
GRAFFITI = "throwupz.ttf"  # rap songs from the 1990s take turns between
SPEW = "Spew.ttf"             # these two, one song each
NINETIES_FONTS = (GRAFFITI, SPEW)
TROPI = "TropiLand.ttf"  # Habits (Stay High), in white


def is_stay_high(title):
    title = title.lower()
    return "stay high" in title and "habits" in title
nineties_turns = {}  # song -> its font, so a replay keeps the same one
GOTHIC_ARTISTS = ("lil peep", "yung lean")
YEARS_FILE = os.path.join(HERE, "song_years.json")
UI_FONTS = ("seguisb.ttf", "segoeui.ttf")  # buttons, clock and chat stay readable
# songs without their own font
FUNKY = os.path.join(HERE, "fonts", "SuperFunky.ttf")   # the default
WATER = os.path.join(HERE, "fonts", "LSDWater.ttf")     # mixed in on key words
JUNIOR = os.path.join(HERE, "fonts", "LSDJunior.ttf")   # takes turns with ransom
COLLAGE = ("ransom", "junior")  # never mixed in one line
song_font = {"file": None}


def is_90s_rap(artist, title):
    """Ask the iTunes song search for genre and year. None if it can't say."""
    query = urllib.parse.urlencode({"term": f"{artist} {plain_name(title)}",
                                    "entity": "song", "limit": 50})
    with urllib.request.urlopen("https://itunes.apple.com/search?" + query, timeout=8) as r:
        items = json.load(r).get("results", [])
    same = [x for x in items
            if plain_name(x.get("trackName")) == plain_name(title)
            and artist.lower() in (x.get("artistName") or "").lower()
            and x.get("releaseDate")]
    if not same:
        return None
    first = min(same, key=lambda x: x["releaseDate"])  # reissues carry later dates
    return (first["releaseDate"][:3] == "199"
            and "rap" in (first.get("primaryGenreName") or "").lower())


def pick_font(track):
    """Runs beside the lyric lookup; sets the font for the song that is playing."""
    try:
        who = " ".join(track).lower()
        chosen = GOTHIC if any(a in who for a in GOTHIC_ARTISTS) else None
        if is_stay_high(track[1]):
            chosen = TROPI
        if not chosen:
            name = " | ".join(track)
            rap = read_json(YEARS_FILE).get(name)
            if rap is None:
                for artist, title in lyric_guesses(track, state.get("source")):
                    rap = is_90s_rap(artist, title)
                    if rap is not None:
                        known = read_json(YEARS_FILE)
                        known[name] = rap
                        write_json(YEARS_FILE, known)
                        break
            if rap:
                fonts = [f for f in NINETIES_FONTS
                         if os.path.exists(os.path.join(HERE, "fonts", f))] or [GRAFFITI]
                chosen = nineties_turns.setdefault(name, fonts[len(nineties_turns) % len(fonts)])
        if chosen and not os.path.exists(os.path.join(HERE, "fonts", chosen)):
            _log(f"Missing font file: fonts/{chosen}")
            chosen = None
        if state.get("track") == track:
            song_font["file"] = chosen
            _log(f"Font for {' - '.join(track)}: {chosen or 'normal'}")
    except Exception as e:
        print("Font lookup failed:", e)


def load_font(name, px, text=""):
    if song_font["file"] and name not in UI_FONTS:
        name = os.path.join(HERE, "fonts", song_font["file"])
    elif (not song_font["file"] and name not in UI_FONTS and not logo_song.get("line")
          and name not in (WATER, JUNIOR, "georgia.ttf") and os.path.exists(FUNKY)):
        name = FUNKY
    return cached_font(name, px, text)


class SpewFont(ImageFont.FreeTypeFont):
    """Spew has no digits and hardly any punctuation. Leave out the punctuation
    it lacks, and use the graffiti font for numbers so none go missing."""

    def __init__(self, path, px):
        super().__init__(path, px)
        self.backup = ImageFont.truetype(os.path.join(HERE, "fonts", GRAFFITI), px)

    def pick(self, text):
        plain = unicodedata.normalize("NFKD", text).replace("$", "S").replace("&", " and ")
        plain = re.sub("[-\u2013\u2014/,]", " ", plain)
        kept = re.sub("[^A-Za-z ().\n]", "", plain)
        if any(c.isdigit() for c in text) or not re.search("[A-Za-z]", kept):
            return self.backup, text
        return super(), kept

    def getbbox(self, text, *args, **kwargs):
        font, text = self.pick(text)
        return font.getbbox(text, *args, **kwargs)

    def getlength(self, text, *args, **kwargs):
        font, text = self.pick(text)
        return font.getlength(text, *args, **kwargs)

    def getmask(self, text, *args, **kwargs):
        font, text = self.pick(text)
        return font.getmask(text, *args, **kwargs)

    def getmask2(self, text, *args, **kwargs):
        font, text = self.pick(text)
        return font.getmask2(text, *args, **kwargs)


@functools.lru_cache(maxsize=256)
def cached_font(name, px, text=""):
    if foreign(text):
        return WindowsFont(windows_face(text), px)
    try:
        if os.path.basename(name) == SPEW:
            return SpewFont(name, px)
        return ImageFont.truetype(os.path.join("C:/Windows/Fonts/", name), px)
    except OSError:
        return ImageFont.load_default(px)


FONTS = ["seguibl.ttf", "georgiaz.ttf", "impact.ttf", "bahnschrift.ttf",
         "ariblk.ttf", "timesbi.ttf", "comicbd.ttf", "courbd.ttf", "trebucbi.ttf"]


def ransom_sprite(word, px):
    """Each letter cut from a different magazine."""
    rng = random.Random(word)
    papers = [((245, 240, 225), (20, 20, 20)), ((25, 25, 25), (250, 250, 245)),
              ((200, 35, 40), (255, 245, 230)), ((250, 205, 50), (30, 20, 10)),
              ((235, 235, 235), (30, 60, 150))]
    scraps = []
    for letter in word:
        if letter == "\xa0":  # gap inside a phrase
            scraps.append(Image.new("RGBA", (px // 3, 1)))
            continue
        paper, ink = rng.choice(papers)
        font = cached_font(rng.choice(FONTS), int(px * rng.uniform(0.75, 1.0)))  # not the song font
        l, t, r, b = font.getbbox(letter)
        edge = max(3, px // 10)
        scrap = Image.new("RGBA", (r - l + edge * 2, max(b - t, px // 2) + edge * 2),
                          paper + (255,))
        ImageDraw.Draw(scrap).text((edge - l, edge - t), letter, font=font, fill=ink)
        scraps.append(scrap.rotate(rng.uniform(-10, 10), Image.BICUBIC, expand=True))
    pad = max(8, px // 6)
    img = Image.new("RGBA", (sum(c.width for c in scraps) + pad * 2,
                             max(c.height for c in scraps) + pad * 2))
    x = pad
    for c in scraps:
        y = (img.height - c.height) // 2 + rng.randint(-pad // 2, pad // 2)
        img.alpha_composite(c, (x, y))
        x += c.width
    return img, pad


def make_sprite(word, px, poster, color, face_name):
    if face_name == JUNIOR:  # bright blocks with a dark edge
        return pop_art(word, load_font(JUNIOR, px, word), px, vivid((255, 255, 255), word))
    if face_name == "ransom" and not (logo_song["on"] and is_stussy(word)) and not foreign(word) and song_font["file"] in (None, GOTHIC):
        return ransom_sprite(word, px)
    if face_name == "ransom":
        face_name = "seguibl.ttf"
    font = load_font(face_name, px, word)
    if custom_lettering():
        return pop_art(word, font, px, vivid(color, word))
    l, t, r, b = font.getbbox(word)
    pad = max(8, px // 4)
    size = (r - l + pad * 2, b - t + pad * 2)
    at = (pad - l, pad - t)
    img = Image.new("RGBA", size, color + (0,))
    if not poster:  # soft halo plus a slight colored ghost
        halo = Image.new("RGBA", size, (255, 190, 220, 0))
        write(ImageDraw.Draw(halo), at, word, font, (255, 190, 220, 210))
        img = halo.filter(ImageFilter.GaussianBlur(px / 10))
        write(ImageDraw.Draw(img), (at[0] + px // 30, at[1]), word, font,
              (120, 220, 255, 150))
    write(ImageDraw.Draw(img), at, word, font, color + (255,))
    return img, pad


# words that never get the spotlight
FILLER = set("""a an and are as at be been but by can cause could do don't for from
    get got had has have he her him his i i'm if in into is it it's its just like
    me my no not of oh on or our out she so some than that that's the their them
    then there these they this those to too up us was we we're were what when
    where which who will with would yeah you you're your""".split())


# pairs that hit as one; add your own here
PHRASES = ["work out", "turn up", "let go", "father of mine"]
# lines containing these always get the fast animations
FAST_PHRASES = ["father of mine"]


def title_phrase(title):
    """The song's name without extras like (feat. ...) or - Remastered."""
    name = re.sub(r"\(.*?\)|\[.*?\]| - .*$", "", title).strip()
    if " " not in name and (len(name) < 3 or name.lower() in FILLER):
        return ""
    return name


def join_phrases(line, title=""):
    """Glue each phrase together with a non-breaking space so it stays one word."""
    name = title_phrase(title)
    for phrase in ([name] if name else []) + PHRASES:
        pattern = r"(?<!\w)" + r"\s+".join(map(re.escape, phrase.split())) + r"(?!\w)"
        line = re.sub(pattern, lambda m: "\xa0".join(m.group().split())
                      + ("" if len(m.group().split()) > 1 else "\xa0"), line, flags=re.I)
    return line


def split_words(line):
    """Split on ordinary spaces only, so joined phrases stay together."""
    return [w for w in line.split(" ") if w]


def key_word(words):
    """Which word to emphasize: -ing words first, then the longest. -1 if none."""
    best, top = -1, 0
    for k, word in enumerate(words):
        if "\xa0" in word:  # a listed phrase always wins
            return k
        w = word.lower().replace("\u2019", "'").strip(".,!?;:\"()-")
        if len(w) < 4 or w in FILLER:
            continue
        score = len(w) + (4 if w.endswith(("ing", "in'")) else 0)
        if score > top:
            best, top = k, score
    return best


def layout(line, start, end, w, h, poster, face_name="seguibl.ttf", mixed=False, cut=None):
    """Stack the words: short ones small, long ones huge, rows staggered."""
    rows = []
    words_in = split_words(line)
    star = key_word(words_in)
    if mixed:
        star = next((k for k, word in enumerate(words_in) if is_stussy(word)), star)
    faces = iter(OTHER_FONTS * (len(words_in) // len(OTHER_FONTS) + 1))
    for n, word in enumerate(words_in):
        big = n == star
        if rows and not big and not rows[-1][0] and len(rows[-1][1]) < 2:
            rows[-1][1].append(word)
        else:
            rows.append((big, [word]))
    built = []
    for big, words in rows:
        px = int(h * (0.22 if big else 0.09))
        color = poster[2] if poster else (255, 214, 40) if big else (255, 255, 255)
        sprites = []
        for x in words:
            face = next(faces) if mixed else face_name
            if cut:
                face = JUNIOR if cut == "junior" else "ransom"
            elif big and not mixed and not song_font["file"] and os.path.exists(WATER):
                face = WATER
            sprites.append(make_sprite(x, px, poster, color, face))
        for im, _ in sprites:
            mark(im, big)
        width = sum(im.width - 2 * pad for im, pad in sprites) + px // 4 * (len(words) - 1)
        built.append((px, sprites, width))
    total = sum(px * 1.05 for px, _, _ in built) or 1
    widest = max((width for _, _, width in built), default=1)
    fit = min(1.0, h * 0.75 / total, w * 0.86 / widest)
    count = sum(len(sp) for _, sp, _ in built)
    step = min(0.32, (end - start) * 0.65 / max(count, 1))
    placed, y, k = [], h / 2 - total * fit / 2, 0
    for r, (px, sprites, width) in enumerate(built):
        shift = (-1 if r % 2 else 1) * min(w * 0.05, (w * 0.9 - width * fit) / 2)
        x = w / 2 - width * fit / 2 + (shift if len(built) > 1 else 0)
        for im, pad in sprites:
            wd = (im.width - 2 * pad) * fit
            im = im.resize((max(1, int(im.width * fit)), max(1, int(im.height * fit))))
            middle = x + wd / 2
            if right_to_left(line):
                middle = w - middle
            placed.append((im, middle, y + px * fit / 2, start + k * step))
            x += wd + px * fit / 4
            k += 1
        y += px * 1.05 * fit
    return placed


def caps(text):
    return text if song_font["file"] == GOTHIC else text.upper()


def word_art(word, px, color, depth=None, box=None, angle=0):
    """One word, optionally with a 3D edge, a highlighter box or a tilt."""
    font = load_font("seguibl.ttf", px, word)
    if (custom_lettering() and (not box or plain_letters())) or logo_for(word, font, px):  # black lettering gets no colored boxes
        img = pop_art(word, font, px, vivid(color, word))[0]
        return img.rotate(angle, Image.BICUBIC, expand=True) if angle else img
    l, t, r, b = font.getbbox(word)
    pad = max(8, px // 5)
    img = Image.new("RGBA", (r - l + pad * 2, b - t + pad * 2), color + (0,))
    d = ImageDraw.Draw(img)
    x, y = pad - l, pad - t
    if box:
        d.rectangle((pad // 2, pad // 2, img.width - pad // 2, img.height - pad // 2), fill=box)
    if depth:
        for k in range(max(2, px // 12), 0, -1):
            write(d, (x + k, y + k), word, font, depth)
    write(d, (x, y), word, font, color)
    return img.rotate(angle, Image.BICUBIC, expand=True) if angle else img


def kinetic(line, start, end, w, h, mode):
    """The styles from the videos: 'slam', 'highlight' and 'single'."""
    words = split_words(line)
    star = key_word(words)
    step = min(0.32, (end - start) * 0.65 / max(len(words), 1))
    out = []

    def put(img, y, when, until=1e9, x=w / 2):
        fit = min(1.0, w * 0.92 / img.width)
        if fit < 1:
            img = img.resize((int(img.width * fit), max(1, int(img.height * fit))))
        out.append((img, x, y, when, until))

    if mode == "single":  # one huge word, the one before it small above
        for k, word in enumerate(words):
            when = start + k * step
            until = when + step if k < len(words) - 1 else 1e9
            put(mark(word_art(word, int(h * (0.3 if k == star else 0.17)),
                         (255, 214, 40) if k == star else (255, 255, 255), depth=(70, 40, 160)), k == star),
                h * 0.53, when, until)
            if k:
                put(word_art(words[k - 1], int(h * 0.065), (170, 160, 255)),
                    h * 0.36, when, until)
    elif mode == "highlight":  # neat stack, lime box on the newest word
        grow = [2.0 if k == star else 1.0 for k in range(len(words))]
        size = min(0.1, 0.68 / max(sum(grow), 1))
        top = h * (0.52 - sum(grow) * size * 1.15 / 2)
        for k, word in enumerate(words):
            y = top + h * size * 1.15 * grow[k] / 2
            top += h * size * 1.15 * grow[k]
            when = start + k * step
            after = when + step if k < len(words) - 1 else 1e9
            px = int(h * size * 0.85 * grow[k])
            put(mark(word_art(word, px, (15, 15, 25), box=(200, 255, 40)), k == star), y, when, after)
            if after < 1e9:
                color = (255, 214, 40) if k == star else (120, 235, 255)
                put(word_art(word, px, color), y, after)  # settled, no second slam
    else:  # slam: giant tilted 3D capitals
        rows, stars = [], []
        for n, word in enumerate(words):
            if rows and n != star and not stars[-1] and len(rows[-1]) + len(word) < 9:
                rows[-1] += " " + word
            else:
                rows.append(word)
                stars.append(n == star)
        step = min(0.6, (end - start) * 0.75 / max(len(rows), 1))
        colors = [((140, 255, 110), (30, 110, 40)), ((255, 214, 40), (160, 90, 0)),
                  ((255, 50, 160), (120, 0, 80))]
        grow = [1.8 if x else 1.0 for x in stars]
        size = min(0.14, 0.66 / max(sum(grow), 1))
        top = h * (0.53 - sum(grow) * size * 1.1 / 2)
        for k, row in enumerate(rows):
            color, edge = colors[k % 3]
            y = top + h * size * 1.1 * grow[k] / 2
            top += h * size * 1.1 * grow[k]
            put(mark(word_art(caps(row), int(h * size * grow[k]), color, depth=edge, angle=6), stars[k]),
                y, start + k * step, x=w / 2 + (-1) ** k * w * 0.04)
    return out


# (background, accent, first text color, second text color)
BOLD = {"neon": ((22, 10, 190), (170, 255, 40), (170, 255, 40), (170, 255, 40)),
        "swap": ((190, 240, 50), (22, 10, 190), (22, 10, 190), (22, 10, 190)),
        "tall": ((180, 205, 255), (90, 110, 230), (12, 18, 60), (12, 18, 60)),
        "duo": ((6, 4, 10), (200, 60, 150), (170, 200, 255), (255, 70, 150))}


def bold_words(line, start, end, w, h, mode):
    """Flat-color styles: huge words, tall newspaper letters, two-tone lines."""
    words = split_words(line)
    star = key_word(words)
    colors = BOLD[mode][2:]
    one_at_a_time = mode in ("swap", "tall")
    stars = [k == star for k in range(len(words))]
    if not one_at_a_time:  # two words to a line, the key word on its own
        rows, stars = [], []
        for n, word in enumerate(words):
            if rows and n != star and not stars[-1] and " " not in rows[-1]:
                rows[-1] += " " + word
            else:
                rows.append(word)
                stars.append(n == star)
        words = rows
    step = min(0.5 if not one_at_a_time else 0.32, (end - start) * 0.65 / max(len(words), 1))
    grow = [1.8 if x else 1.0 for x in stars]
    size = min(0.14, 0.66 / max(sum(grow) * 1.15, 1))
    top = h * (0.52 - sum(grow) * size * 1.15 / 2)
    out = []
    for k, word in enumerate(words):
        when = start + k * step
        color = colors[k % 2]
        until = 1e9
        small = 1.0 if stars[k] or star < 0 else 0.6
        if mode == "tall":
            img = word_art(caps(word), int(h * 0.2 * small), color)
            img = img.resize((max(1, int(img.width * 0.75)), int(img.height * 2.4)))
        else:
            px = h * 0.3 * small if mode == "swap" else h * size * grow[k]
            img = word_art(word, int(px), color)
        fit = min(1.0, w * 0.9 / img.width, h * 0.75 / img.height)
        if fit < 1:
            img = img.resize((max(1, int(img.width * fit)), max(1, int(img.height * fit))))
        y = h * 0.52
        if one_at_a_time:
            if k < len(words) - 1:
                until = when + step
        else:
            y = top + h * size * 1.15 * grow[k] / 2
            top += h * size * 1.15 * grow[k]
        out.append((mark(img, stars[k]), w / 2, y, when, until))
    return out


# text colors for the rolling "drum" style, one per lyric line
DRUM_COLORS = [(255, 48, 25), (245, 205, 155), (228, 218, 255), (255, 135, 135)]


def drum_words(line, start, end, w, h, color):
    """One sprite per word, plus the time each one rolls to the front."""
    words = split_words(line)
    step = min(0.4, (end - start) * 0.7 / max(len(words), 1))
    out = []
    for k, word in enumerate(words):
        img = word_art(word, int(h * 0.27), color)
        fit = min(1.0, w * 0.8 / img.width)
        if fit < 1:
            img = img.resize((int(img.width * fit), max(1, int(img.height * fit))))
        out.append((img, start + k * step))
    return out


def paint_drum(frame, words, pos):
    """Words on a turning wheel: big in front, the last and next ones tipped away."""
    w, h = frame.size
    turn, moving, roll = -1.0, 0.0, 0.22
    for _, when in words:
        p = min(1.0, max(0.0, (pos - when) / roll))
        turn += p * p * (3 - 2 * p)
        moving = max(moving, math.sin(math.pi * p))
    # farthest first, so the front word is drawn on top
    for k in sorted(range(len(words)), key=lambda k: -abs(k - turn)):
        d = k - turn
        if abs(d) >= 1.45:
            continue
        angle = d * math.radians(62)
        near = min(1.0, abs(d))
        size = 1 - 0.6 * near
        img = words[k][0]
        sp = img.resize((max(1, int(img.width * size)),
                         max(1, int(img.height * size * max(0.2, math.cos(angle))))),
                        Image.BILINEAR)
        if moving > 0.25:  # streak it up and down while the wheel turns
            squash = 1 + moving * 5
            sp = sp.resize((sp.width, max(1, int(sp.height / squash))),
                           Image.BOX).resize(sp.size, Image.BILINEAR)
        sp = sp.rotate(7 * moving, Image.BILINEAR, expand=True)
        fade = (1 - 0.4 * near) * min(1.0, (1.45 - abs(d)) * 3)
        alpha = sp.getchannel("A").point(lambda a: int(a * fade))
        y = h * 0.5 + h * 0.27 * math.sin(angle)
        frame.paste(sp, (int(w / 2 - sp.width / 2), int(y - sp.height / 2)), alpha)


def blurred_backdrop(colors_from, w, h, t):
    """Dark, out-of-focus patches of the cover that drift slowly."""
    if colors_from:
        small = colors_from.resize((12, 12), Image.BILINEAR)
    else:
        small = Image.new("RGB", (12, 12), (90, 40, 60))
        ImageDraw.Draw(small).ellipse((1, 2, 8, 9), fill=(150, 90, 60))
    small = small.resize((96, 96), Image.BICUBIC).filter(ImageFilter.GaussianBlur(5))
    x = int(8 + 8 * math.sin(t * 0.4))
    y = int(22 + 20 * math.cos(t * 0.3))
    part = small.crop((x, y, x + 80, y + 45)).point(lambda v: v * 45 // 100)
    return part.resize((w, h), Image.BICUBIC)


def mark(img, is_key=True):
    """Tag a sprite so paint() gives it the key-word animation."""
    img.info["star"] = is_key
    return img


def paint_key(frame, im, x, y, age, pop):
    """Punch in from big, shake, flash a glow, then keep pulsing."""
    p = min(1.0, age / (pop * 1.6))
    shake = max(0.0, 1 - age / 0.5)
    scale = 1 + 0.6 * (1 - p) ** 3
    if p >= 1:
        scale += 0.06 * max(0.0, math.sin(age * 8)) ** 2
    # never build a picture much bigger than the screen: that is what stutters
    scale = min(scale, max(1.0, frame.width / im.width, frame.height / im.height))
    sp = im
    if abs(scale - 1) > 0.01:
        sp = im.resize((int(im.width * scale), int(im.height * scale)), Image.NEAREST
                       if p < 1 else Image.BILINEAR)
    if shake:
        sp = sp.rotate(7 * shake * math.sin(age * 30), Image.NEAREST, expand=True)
    x += frame.width * 0.01 * shake * math.sin(age * 47)
    if age < 0.45 and not song_font["file"]:  # soft glow, worked out at an eighth of the size
        pad = sp.height // 3
        full = (sp.width + pad * 2, sp.height + pad * 2)
        tiny = Image.new("L", (max(1, full[0] // 8), max(1, full[1] // 8)))
        tiny.paste(sp.getchannel("A").resize((max(1, sp.width // 8), max(1, sp.height // 8))),
                   (pad // 8, pad // 8))
        strength = 1.6 * (1 - age / 0.45)
        glow = tiny.filter(ImageFilter.GaussianBlur(max(1, pad // 24)))
        glow = glow.point(lambda a: int(min(255, a * strength))).resize(full, Image.BILINEAR)
        frame.paste((255, 255, 255), (int(x - full[0] / 2), int(y - full[1] / 2)), glow)
    frame.paste(sp, (int(x - sp.width / 2), int(y - sp.height / 2)), sp)


def paint(frame, words, pos, poster, pop=0.22):
    for im, x, y, when, *until in words:
        age = pos - when
        if age < 0 or (until and pos >= until[0]):
            continue
        if im.info.get("star"):
            paint_key(frame, im, x, y, age, pop)
            continue
        p = min(1.0, age / pop)
        q = p - 1
        ease = 1 + 2.7 * q ** 3 + 1.7 * q ** 2  # overshoot
        scale = 1 + (1 - ease) * (0.7 if poster else -0.45)
        sp = im.resize((max(1, int(im.width * scale)), max(1, int(im.height * scale))),
                       Image.BILINEAR)
        if p < 1:  # fade in from a blur
            sp = sp.filter(ImageFilter.GaussianBlur((1 - p) * 9))
            sp.putalpha(sp.getchannel("A").point(lambda a: int(a * min(1, p * 1.6))))
        drift = math.sin(age * 1.7 + x) * frame.height * 0.004
        frame.paste(sp, (int(x - sp.width / 2),
                         int(y - sp.height / 2 + drift + (1 - p) * frame.height * 0.04)), sp)


BARS = 48
audio = {"data": np.zeros(2048), "at": 0.0, "rate": 48000, "heard": 0.0,
         "peak": 1.0, "levels": np.zeros(BARS),
         "onsets": np.zeros(0), "last": None}

# (kinetic style, bold style or None) to rotate through, one per lyric line
STYLES = {
    "slow": [("stack", None), ("drum", None), ("highlight", None), ("stack", "duo")],
    "medium": [("highlight", None), ("drum", None), ("single", None), ("stack", "neon"), ("stack", None)],
    "fast": [("slam", None), ("drum", None), ("stack", None), ("slam", None), ("stack", "neon")],
}


def estimate_bpm(onsets, fps):
    """Find the beat spacing that repeats best; None if it can't tell yet."""
    if len(onsets) < fps * 6:
        return None
    x = onsets - onsets.mean()
    energy = np.dot(x, x)
    if energy < 1e-6:
        return None
    lags = np.arange(int(fps * 60 / 180), int(fps * 60 / 65) + 2)
    scores = np.array([np.dot(x[k:], x[:-k]) / (len(x) - k) for k in lags])
    bpms = 60 * fps / lags
    # lean toward common tempos so half or double speed is picked less often
    scores = scores * np.exp(-0.5 * (np.log2(bpms / 115) / 0.9) ** 2)
    best = int(scores.argmax())
    if scores[best] <= 0.08 * energy / len(x):
        return None
    return float(bpms[best])


def speed_of(bpm, line, seconds):
    """slow / medium / fast. Quickly sung lines are fast whatever the beat is."""
    if any(p in line.lower() for p in FAST_PHRASES):
        return "fast"
    if len(line.split()) / max(seconds, 0.5) > 3:
        return "fast"
    if bpm:
        return "slow" if bpm < 95 else "fast" if bpm > 125 else "medium"
    rate = len(line.split()) / max(seconds, 0.5)
    return "slow" if rate < 1.5 else "medium"


def start_audio():
    """Listen to whatever is playing on the default speakers."""
    try:
        p = pyaudio.PyAudio()
        dev = p.get_default_wasapi_loopback()
        channels = dev["maxInputChannels"]
        audio["rate"] = int(dev["defaultSampleRate"])

        def heard(raw, count, timing, status):
            x = np.frombuffer(raw, dtype=np.int16).reshape(-1, channels).mean(axis=1)
            audio["data"] = np.concatenate((audio["data"], x))[-2048:]
            audio["at"] = time.time()
            if np.abs(x).max() > 50:  # real sound, not silence
                audio["heard"] = audio["at"]
            # how much louder each frequency just got: spikes on beats
            mag = np.log1p(np.abs(np.fft.rfft(x, 1024)) / 1000)
            if audio["last"] is not None:
                flux = np.maximum(mag - audio["last"], 0).sum()
                keep = int(audio["rate"] / 1024 * 10)  # about 10 seconds
                audio["onsets"] = np.append(audio["onsets"], flux)[-keep:]
            audio["last"] = mag
            return (None, pyaudio.paContinue)

        return p, p.open(format=pyaudio.paInt16, channels=channels, rate=audio["rate"],
                         input=True, input_device_index=dev["index"],
                         frames_per_buffer=1024, stream_callback=heard)
    except Exception as e:
        print("Sound bars unavailable:", e)


def stop_audio(sound):
    if not sound:
        return
    p, stream = sound
    for close in (stream.stop_stream, stream.close, p.terminate):
        try:
            close()
        except Exception as e:
            print("Closing sound capture:", e)


def keep_listening():
    """If music plays but nothing is heard, the sound probably moved to another
    device (such as a TV), so start listening again on the current one."""
    sound, tried, wait = start_audio(), time.time(), 4
    while True:
        time.sleep(1)
        now = time.time()
        if audio["heard"] > tried:
            wait = 4
        if state["playing"] and now - max(audio["heard"], tried) > wait:
            stop_audio(sound)
            sound, tried = start_audio(), time.time()
            wait = 15  # still nothing: don't keep retrying quickly


def draw_bars(frame, color, tv=False, playing=False, bpm=None, height=0.55):
    levels = np.zeros(BARS)
    if time.time() - audio["at"] < 0.2:
        spec = np.abs(np.fft.rfft(audio["data"] * np.hanning(2048)))
        edges = np.geomspace(40, 14000, BARS + 1) * 2048 / audio["rate"]
        bands = np.array([spec[int(a):max(int(b), int(a) + 1)].max()
                          for a, b in zip(edges[:-1], edges[1:])])
        audio["peak"] = max(bands.max(), audio["peak"] * 0.99, 2000.0)
        db = 20 * np.log10(bands / audio["peak"] + 1e-6)
        levels = np.clip((db + 40) / 40, 0, 1)
    if tv and playing and time.time() - audio["heard"] > 2:
        # no sound to read (it plays on another device): bounce to the beat anyway
        now = time.time()
        kick = 1 - (now * (bpm or 100) / 60) % 1
        wave = np.abs(np.sin(np.arange(BARS) * 0.45 + now * 3.1))
        levels = 0.12 + 0.6 * wave * (0.35 + 0.65 * kick ** 2)
    audio["levels"] = np.maximum(levels, audio["levels"] * 0.82)  # fast up, slow down
    w, h = frame.size
    d = ImageDraw.Draw(frame, "RGBA")
    shown = audio["levels"]
    if tv:  # half as many, twice as thick: clearer from the couch
        shown = shown.reshape(-1, 2).max(axis=1)
    # TVs can cut off the edges of the picture, so TV mode keeps the bars inside
    side, base = (w * 0.03, h * 0.96) if tv else (0, h + 8)
    slot = (w - 2 * side) / len(shown)
    for i, v in enumerate(shown):
        d.rounded_rectangle((side + i * slot + slot * 0.15, base - max(10, v * h * height),
                             side + (i + 1) * slot - slot * 0.15, base),
                            radius=8, fill=color + (190 if tv else 110,))


def ripple(frame, x, y, age):
    """Bend the picture in an expanding ring around (x, y)."""
    w, h = frame.size
    a = np.asarray(frame.resize((w // 2, h // 2), Image.BILINEAR))
    yy, xx = np.indices(a.shape[:2], dtype=np.float32)
    dx, dy = xx - x / 2, yy - y / 2
    dist = np.sqrt(dx * dx + dy * dy) + 1e-3
    off = dist - age * w * 0.3  # distance from the wave front
    wave = np.sin(off * 0.09) * np.exp(-(off / 70) ** 2) * 22 * max(0, 1 - age / 2.2)
    sx = np.clip(xx + dx / dist * wave, 0, a.shape[1] - 1).astype(np.intp)
    sy = np.clip(yy + dy / dist * wave, 0, a.shape[0] - 1).astype(np.intp)
    out = np.clip(a[sy, sx] + wave[..., None] * 2, 0, 255).astype(np.uint8)
    return Image.fromarray(out).resize((w, h), Image.BILINEAR)


intro_cache = {}


def intro_card(cover, w, h):
    side = max(w, h)
    big = cover.resize((side, side), Image.BILINEAR)
    left, top = (side - w) // 2, (side - h) // 2
    card = big.crop((left, top, left + w, top + h))  # blurred backdrop
    card = card.filter(ImageFilter.BoxBlur(h // 30)).point(lambda v: v * 6 // 10)
    fit = min(w, h)  # the whole cover, nothing cut off
    card.paste(cover.resize((fit, fit), Image.BICUBIC), ((w - fit) // 2, (h - fit) // 2))
    return card


def intro(frame, cover, age):
    """New song: cover fills the window, ripples, then flies up."""
    w, h = frame.size
    if intro_cache.get("cover") is not cover or intro_cache["card"].size != (w, h):
        intro_cache.update(cover=cover, card=intro_card(cover, w, h))
    card = intro_cache["card"]
    if 0.3 < age < 2.3:
        card = ripple(card, w / 2, h / 2, age - 0.3)
    if age < 0.3:
        return Image.blend(frame, card, age / 0.3)
    up = max(0.0, (age - 2.3) / 0.7)
    frame.paste(card, (0, -int(h * up ** 3)))
    return frame


def liquid(img, t):
    """Swirl a small image so the colors flow like liquid."""
    a = np.asarray(img)
    h, w = a.shape[:2]
    y, x = np.indices((h, w))
    sx = (x + 9 * np.sin(y / 9 + t * 1.3) + 5 * np.sin((x + y) / 13 - t)).astype(int)
    sy = (y + 7 * np.cos(x / 11 + t * 1.1)).astype(int)
    return Image.fromarray(a[np.clip(sy, 0, h - 1), np.clip(sx, 0, w - 1)])


def waves_and_bubbles(frame, color, t, bass):
    """Rolling waves and rising circles for the color-block style."""
    w, h = frame.size
    d = ImageDraw.Draw(frame, "RGBA")
    for k in range(3):
        top = [(x, h * (0.68 + k * 0.1) + math.sin(x / w * 9 + t * (1.5 + k * 0.6) + k * 2)
                * h * (0.04 + bass * 0.05)) for x in range(0, w + 40, 40)]
        d.polygon(top + [(w + 40, h), (0, h)], fill=color + (70,))
    for k in range(14):
        r = h * (0.012 + (k % 4) * 0.01) * (1 + bass)
        x = (k * 0.137 % 1) * w + math.sin(t + k) * w * 0.03
        y = h * 1.1 - (t * (0.05 + (k % 5) * 0.015) + k * 0.29) % 1.2 * h
        d.ellipse((x - r, y - r, x + r, y + r), fill=(255, 255, 255, 70))


def psychedelic(t, hue, bass):
    """Slowly turning kaleidoscope tunnel. Smooth on purpose: no strobing."""
    y, x = np.mgrid[-1:1:180j, -1.78:1.78:320j]
    r = np.sqrt(x * x + y * y) + 0.05
    a = np.arctan2(y, x) + t * 0.12
    a = np.abs((a % (math.pi / 4)) - math.pi / 8)  # mirrored slices
    u, v = r * np.cos(a), r * np.sin(a)
    f = (np.sin(9 * u + 3 * np.sin(7 * v + t)) + np.sin(5 / r + t * 2)
         + np.sin(12 * v - t * 1.4 + 2 * np.sin(4 * r - t)))
    phase = f[..., None] * 1.3 + hue + t * 0.35 + np.array([0.0, 2.1, 4.2])
    rgb = (0.5 + 0.5 * np.cos(phase)) * (150 + 70 * bass)
    rgb *= np.clip(r * 1.4, 0.25, 1)[..., None]  # calm center behind the words
    return Image.fromarray(np.clip(rgb, 0, 255).astype(np.uint8))


page_cache = {}


def page_view(lines, i, pos, start, end, w, h):
    """The lyrics set as a book page, with the camera following the current word."""
    size = int(h * 0.085)
    key = (id(lines), w, h, song_font["file"])
    if page_cache.get("key") != key:
        font = load_font("georgia.ttf", size, " ".join(text for _, text in lines))
        x, y, words = 0, 0, []
        for n, (_, text) in enumerate(lines):
            for k, word in enumerate(text.split()):
                width = font.getlength(word)
                if x + width > w * 1.5:
                    x, y = 0, y + size * 1.3
                words.append((n, k, word, x, y, width))
                x += width + size * 0.3
        page_cache.update(key=key, font=font, words=words, cam=None)
    font, words = page_cache["font"], page_cache["words"]
    mine = [item for item in words if item[0] == i]
    frame = Image.new("RGB", (w, h), (214, 236, 250))
    if not mine:
        return frame
    step = min(0.4, (end - start) * 0.7 / len(mine))
    current = mine[max(0, min(len(mine) - 1, int((pos - start) / step)))]
    goal = (current[3] + current[5] / 2, current[4])
    cam = page_cache["cam"] or goal
    cam = (cam[0] + (goal[0] - cam[0]) * 0.22, cam[1] + (goal[1] - cam[1]) * 0.22)
    page_cache["cam"] = cam
    d = ImageDraw.Draw(frame)
    for item in words:
        x, y = item[3] - cam[0] + w / 2, item[4] - cam[1] + h / 2
        if right_to_left(item[2]):
            x = w - x - item[5]
        if -item[5] < x < w and -size * 1.5 < y < h + size:
            if item is current and not black_letters():
                d.rounded_rectangle((x - 10, y - size * 0.6, x + item[5] + 10, y + size * 0.65),
                                    radius=14, fill=(205, 255, 50))
            write(d, (x, y), item[2], font,
                  (0, 0, 0) if black_letters() else (25, 45, 90), anchor="lm")
    return frame


ITUNES_BUTTONS = {"try_toggle_play_pause_async": "PlayPause",
                  "try_skip_next_async": "NextTrack",
                  "try_skip_previous_async": "BackTrack"}


async def player_session(kind):
    """The Windows media session for that kind of player, preferring a playing one."""
    manager = await Manager.request_async()
    mine = [s for s in manager.get_sessions()
            if session_kind(s.source_app_user_model_id) == kind]
    if kind == "web":  # the very tab on screen, not just any browser media
        same = []
        for s in mine:
            info = await s.try_get_media_properties_async()
            if (info.artist, info.title) == state.get("track"):
                same.append(s)
        mine = same
    mine.sort(key=lambda s: int(s.get_playback_info().playback_status) != 4)
    return mine[0] if mine else None


def shown_player():
    source = state.get("source")
    return source if source in ("itunes", "apple", "web") else "windows"


async def media(command, kind):
    s = await player_session(kind)
    if s:
        await getattr(s, command)()
    else:
        print("Open your player on this PC to use the buttons.")


def send_media(command):
    kind = shown_player()

    def run():
        try:
            if kind == "itunes":
                with_itunes(lambda app: getattr(app, ITUNES_BUTTONS[command])())
            else:
                asyncio.run(media(command, kind))
        except Exception as e:
            print("Playback button failed:", e)
    threading.Thread(target=run, daemon=True).start()


async def windows_seek(seconds, kind):
    """Move a player on this PC to a time in the song."""
    s = await player_session(kind)
    if not s:
        return False
    return await s.try_change_playback_position_async(int(seconds * 10_000_000))


def itunes_seek(app, seconds):
    app.PlayerPosition = int(seconds)
    itunes_thread["clock"] = None
    return True


def seek_song(seconds):
    """Jump there at once on screen, then tell Spotify."""
    hold = time.time() + 4
    kind = shown_player()
    state.update(pos=seconds, at=time.time(), seek_hold=hold)

    def run():
        done = False
        # the web API follows whichever device is playing (needs Premium)
        if state.get("source") == "spotify" and spotify["token"].get("refresh_token"):
            try:
                spotify_call("PUT", f"me/player/seek?position_ms={int(seconds * 1000)}")
                done = True
            except Exception as e:
                print("Spotify seek failed, trying Windows:", e)
        if not done:
            try:
                if kind == "itunes":
                    done = with_itunes(lambda app: itunes_seek(app, seconds))
                else:
                    done = asyncio.run(windows_seek(seconds, kind))
            except Exception as e:
                print("Seek failed:", e)
        if not done and state.get("seek_hold") == hold:
            state["seek_hold"] = 0  # let the clock go back to the truth
            print("Couldn't scrub this player.")
    threading.Thread(target=run, daemon=True).start()


def clock(seconds):
    return f"{int(seconds) // 60}:{int(seconds) % 60:02d}"


def scrub_track(w, h):
    """Left end, right end and height of the scrubber line."""
    u = h * 0.065
    return w / 2 - 4.9 * u, w / 2 + 4.9 * u, h * 0.92 - 1.43 * u


def scrub_fraction(x, w, h):
    left, right, _ = scrub_track(w, h)
    return min(1.0, max(0.0, (x - left) / (right - left)))


def draw_scrubber(frame, pos, duration):
    w, h = frame.size
    u = h * 0.065
    left, right, y = scrub_track(w, h)
    x = left + (right - left) * min(1.0, max(0.0, pos / duration))
    d = ImageDraw.Draw(frame, "RGBA")
    d.rounded_rectangle((w / 2 - 6 * u, y - 0.33 * u, w / 2 + 6 * u, y + 0.33 * u),
                        radius=0.33 * u, fill=(38, 38, 46, 232))
    thick = max(2, u * 0.07)
    d.rounded_rectangle((left, y - thick, right, y + thick), radius=thick, fill=(100, 100, 115))
    d.rounded_rectangle((left, y - thick, max(x, left + thick * 2), y + thick),
                        radius=thick, fill=(70, 200, 255))
    r = u * 0.2
    d.ellipse((x - r, y - r, x + r, y + r), fill=(255, 255, 255))
    font = load_font("seguisb.ttf", max(8, int(u * 0.3)))
    d.text((w / 2 - 5.45 * u, y), clock(pos), font=font, anchor="mm", fill=(255, 255, 255))
    d.text((w / 2 + 5.45 * u, y), clock(duration), font=font, anchor="mm", fill=(255, 255, 255))


def blit(window, frame, w, h):
    """Have Windows stretch a small frame over the whole window."""
    u, gdi = ctypes.WinDLL("user32"), ctypes.WinDLL("gdi32")
    H, I = wintypes.HANDLE, ctypes.c_int
    u.GetDC.argtypes, u.GetDC.restype = [H], H
    u.ReleaseDC.argtypes = [H, H]
    gdi.SetStretchBltMode.argtypes = [H, I]
    gdi.StretchDIBits.argtypes = [H] + [I] * 8 + [ctypes.c_char_p, ctypes.c_char_p,
                                                ctypes.c_uint, wintypes.DWORD]
    info = struct.pack("<IiiHHIIiiII", 40, frame.width, -frame.height, 1, 32,
                       0, 0, 0, 0, 0, 0)
    dc = u.GetDC(window)
    gdi.SetStretchBltMode(dc, 3)  # the quick kind of stretching
    done = gdi.StretchDIBits(dc, 0, 0, w, h, 0, 0, frame.width, frame.height,
                             frame.tobytes("raw", "BGRX"), info, 0, 0x00CC0020)
    u.ReleaseDC(window, dc)
    return done > 0


# ---------------- search and play ----------------
def spotify_call(method, path, body=None):
    if time.time() > spotify["token"].get("expires", 0):
        get_token({"grant_type": "refresh_token",
                   "refresh_token": spotify["token"]["refresh_token"]})
    req = urllib.request.Request(
        "https://api.spotify.com/v1/" + path, method=method,
        data=json.dumps(body).encode() if body else b"" if method == "PUT" else None,
        headers={"Authorization": "Bearer " + spotify["token"]["access_token"],
                 "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=8) as r:
        raw = r.read()
    try:
        return json.loads(raw)
    except ValueError:
        return {}


def find_songs(words):
    """(label, uri) for the best matches."""
    query = urllib.parse.urlencode({"q": words, "type": "track", "limit": 8})
    items = spotify_call("GET", "search?" + query)["tracks"]["items"]
    return [(f"{t['name']}  \u2014  {t['artists'][0]['name']}", t["uri"]) for t in items if t]


def play_song(uri):
    """Play it without bringing Spotify up. Returns "" or what went wrong."""
    try:
        try:
            spotify_call("PUT", "me/player/play", {"uris": [uri]})
        except urllib.error.HTTPError as e:
            if e.code != 404:  # 404: no device is active yet
                raise
            devices = spotify_call("GET", "me/player/devices")["devices"]
            if not devices:
                return "Spotify isn't running. Open it once and minimize it."
            devices.sort(key=lambda d: d.get("type") != "Computer")
            spotify_call("PUT", "me/player/play?device_id=" + devices[0]["id"], {"uris": [uri]})
        return ""
    except urllib.error.HTTPError as e:
        print("Couldn't play:", e)
        if e.code == 403:
            return "Spotify refused. Playing a chosen song needs Premium."
        return f"Spotify error {e.code}. Try again."
    except Exception as e:
        print("Couldn't play:", e)
        return "Couldn't reach Spotify."


# ---------------- Upside Down: an original monkey ----------------
# ---------------- the hopping lowrider ----------------
LOWRIDER_SONGS = ("lowrider", "boyznthehood")
lowrider_cache = {}


def is_lowrider(track):
    title = re.sub(r"[^a-z]", "", (track or ("", ""))[1].lower())
    return any(name in title for name in LOWRIDER_SONGS)


def lowrider_body():
    """A long, low coupe seen from the side, facing right."""
    img = Image.new("RGBA", (600, 220))
    d = ImageDraw.Draw(img)
    chrome, paint_job, glass = (225, 230, 238), (120, 20, 150), (150, 215, 240)
    d.polygon([(170, 100), (215, 45), (370, 45), (430, 100)], fill=paint_job)  # roof
    d.polygon([(190, 98), (225, 58), (285, 58), (285, 98)], fill=glass)
    d.polygon([(298, 98), (298, 58), (362, 58), (405, 98)], fill=glass)
    d.rounded_rectangle((20, 95, 580, 165), radius=24, fill=paint_job)
    d.line((35, 118, 565, 118), fill=(255, 205, 60), width=6)  # gold pinstripe
    d.line((60, 130, 250, 130, 300, 122, 540, 122), fill=(255, 205, 60), width=2)
    d.rounded_rectangle((8, 145, 80, 165), radius=8, fill=chrome)
    d.rounded_rectangle((520, 145, 592, 165), radius=8, fill=chrome)
    d.ellipse((560, 100, 582, 122), fill=(255, 245, 180))
    d.rectangle((22, 102, 34, 128), fill=(230, 40, 40))
    for x in (130, 470):  # wheel wells
        d.pieslice((x - 56, 112, x + 56, 224), 180, 360, fill=(20, 10, 25))
    return img


def lowrider_wheel():
    img = Image.new("RGBA", (96, 96))
    d = ImageDraw.Draw(img)
    for r, color in ((47, (15, 15, 18)), (37, (245, 245, 240)), (27, (15, 15, 18)),
                     (22, (215, 220, 228))):
        d.ellipse((48 - r, 48 - r, 48 + r, 48 + r), fill=color)
    for k in range(12):  # wire spokes
        a = k * math.pi / 6
        d.line((48, 48, 48 + 22 * math.cos(a), 48 + 22 * math.sin(a)),
               fill=(110, 115, 130), width=2)
    d.ellipse((42, 42, 54, 54), fill=(255, 205, 60))
    return img


def paint_lowrider(frame, pos, bpm):
    """Front hop, front hop, rear hop, then all four off the ground."""
    if not lowrider_cache:
        lowrider_cache.update(body=lowrider_body(), wheel=lowrider_wheel())
    beat = 60.0 / (bpm or 90)
    while beat < 0.55:  # too quick to see: hop every other beat
        beat *= 2
    count, phase = divmod(max(0.0, pos) / beat, 1.0)
    jump = math.sin(math.pi * min(1.0, phase / 0.7))  # up and down, then rest
    move = int(count) % 4
    lift_rear = 70 * jump if move == 2 else 0
    lift_front = 110 * jump if move in (0, 1) else 0
    if move == 3:
        lift_rear = lift_front = 75 * jump
    car = Image.new("RGBA", (660, 420))
    d = ImageDraw.Draw(car)
    ground = 400
    angle = math.degrees(math.atan2(lift_front - lift_rear, 340))
    body = lowrider_cache["body"].rotate(angle, Image.BILINEAR, expand=True)
    middle_y = ground - 110 - (lift_front + lift_rear) / 2
    for x, lift in ((160, lift_rear), (500, lift_front)):
        wheel_y = ground - 48 - lift * 0.45  # wheels trail the body
        axle_y = middle_y + 45 - (x - 330) * math.tan(math.radians(angle))
        d.line((x, axle_y, x, wheel_y), fill=(200, 205, 215, 255), width=12)  # hydraulics
    car.alpha_composite(body, (330 - body.width // 2, max(0, int(middle_y - body.height / 2))))
    for x, lift in ((160, lift_rear), (500, lift_front)):
        car.alpha_composite(lowrider_cache["wheel"], (x - 48, int(ground - 96 - lift * 0.45)))
    width = int(frame.width * 0.4)
    car = car.resize((width, width * 420 // 660), Image.BILINEAR)
    left, top = int(frame.width * 0.45), int(frame.height * 0.97) - car.height
    shadow = ImageDraw.Draw(frame, "RGBA")
    base = top + car.height * ground / 420
    shadow.ellipse((left + width * 0.1, base - width * 0.02,
                    left + width * 0.9, base + width * 0.02), fill=(0, 0, 0, 90))
    frame.paste(car, (left, top), car)


# ---------------- tap timing: F8 starts and saves, F9 marks each word ----------------
TAPS_FILE = os.path.join(HERE, "taps.json")
tapping = {"on": False, "song": "", "times": [], "version": 0}


def song_name():
    return " | ".join(state.get("track") or ())


def finish_taps():
    """File each tap under the lyric line it was sung in, then save."""
    tapping["on"] = False
    lines, found = state["lines"], {}
    if song_name() != tapping["song"]:  # the song changed while tapping
        lines = read_json(CACHE_FILE).get(tapping["song"], [])
    for t in tapping["times"]:
        i = sum(1 for start, _ in lines if start <= t + 0.25) - 1
        if i >= 0:
            found.setdefault(str(i), []).append(round(t, 3))
    if found:
        taps = read_json(TAPS_FILE)
        taps.setdefault(tapping["song"], {}).update(found)
        write_json(TAPS_FILE, taps)
        tapping["version"] += 1
    sync_log(f"tap timing saved for {tapping['song']}: {len(found)} lines")


def watch_tap_keys():
    down = ctypes.windll.user32.GetAsyncKeyState
    held = {0x77: False, 0x78: False}  # F8, F9
    while True:
        for key in held:
            pressed = bool(down(key) & 0x8000)
            if pressed and not held[key]:
                if key == 0x77 and tapping["on"]:
                    finish_taps()
                elif key == 0x77 and state["lines"]:
                    tapping.update(on=True, song=song_name(), times=[])
                elif tapping["on"] and state["playing"]:
                    tapping["times"].append(state["pos"] + time.time() - state["at"])
            held[key] = pressed
        if tapping["on"] and song_name() != tapping["song"]:
            finish_taps()
        time.sleep(0.005)


def tapped_words(line, times, shift, w, h):
    """Each word appears exactly when it was tapped."""
    words = line.split()
    star = key_word(words)
    images = [word_art(word, int(h * (0.17 if k == star else 0.1)),
                       (255, 214, 40) if k == star else (255, 255, 255), depth=(70, 40, 160))
              for k, word in enumerate(words)]
    rows, width = [[]], 0
    for k, img in enumerate(images):
        if rows[-1] and width + img.width > w * 0.85:
            rows.append([])
            width = 0
        rows[-1].append(k)
        width += img.width
    heights = [max((images[k].height for k in row), default=0) for row in rows]
    fit = min(1.0, h * 0.7 / max(sum(heights), 1))
    y, out = h * 0.5 - sum(heights) * fit / 2, []
    for row, height in zip(rows, heights):
        x = w / 2 - sum(images[k].width for k in row) * fit / 2
        for k in row:
            img = images[k]
            if fit < 1:
                img = img.resize((max(1, int(img.width * fit)), max(1, int(img.height * fit))))
            # words you didn't tap follow just after the last one you did
            when = times[k] if k < len(times) else times[-1] + 0.15 * (k - len(times) + 1)
            out.append((mark(img, k == star), x + img.width / 2, y + height * fit / 2,
                        when + shift, 1e9))
            x += img.width
        y += height * fit
    return out


def is_upside_down(track):
    artist, name = track or ("", "")
    return "jack johnson" in artist.lower() and "upside down" in name.lower()


def spider_monkey(size, t):
    img = Image.new("RGBA", (400, 400))
    d = ImageDraw.Draw(img)
    fur, face, dark = (78, 82, 100), (236, 232, 224), (30, 24, 34)
    curl = 14 * math.sin(t * 4)
    d.line([(250, 370), (330, 360), (372, 290 + curl), (362, 205 + curl), (318, 200 + curl),
            (312, 242 + curl), (340, 248 + curl)], fill=fur, width=22, joint="curve")  # long tail
    d.ellipse((135, 265, 265, 440), fill=fur)
    for side in (-1, 1):  # small round ears
        x = 200 + side * 112
        d.ellipse((x - 30, 150, x + 30, 210), fill=fur)
        d.ellipse((x - 15, 165, x + 15, 195), fill=(200, 150, 150))
    d.ellipse((90, 80, 310, 305), fill=fur)
    for k, lean in enumerate((-30, 0, 30)):  # wild tuft of hair
        d.polygon([(178 + k * 11, 95), (200 + lean + 6 * math.sin(t * 6), 28), (202 + k * 11, 95)], fill=fur)
    for box in ((118, 135, 210, 235), (190, 135, 282, 235), (132, 190, 268, 295)):
        d.ellipse(box, fill=face)
    look_x, look_y = 9 * math.sin(t * 2.3), 7 * math.cos(t * 3.1)
    for x in (165, 235):  # wide, darting eyes
        d.ellipse((x - 27, 158, x + 27, 214), fill=(255, 255, 255), outline=dark, width=4)
        d.ellipse((x - 15 + look_x, 171 + look_y, x + 15 + look_x, 203 + look_y), fill=(120, 70, 20))
        d.ellipse((x - 8 + look_x, 178 + look_y, x + 8 + look_x, 196 + look_y), fill=dark)
    for x in (188, 212):
        d.ellipse((x - 5, 230, x + 5, 240), fill=dark)
    open_wide = 8 + 8 * abs(math.sin(t * 3))
    d.ellipse((178, 254, 222, 254 + open_wide * 1.6), fill=dark)  # "ooh!"
    d.polygon([(130, 290), (270, 290), (255, 318), (145, 318)], fill=(205, 45, 60))  # scarf
    d.polygon([(235, 310), (268, 310), (282, 385), (248, 375)], fill=(205, 45, 60))
    lens_x = 95 + 18 * math.sin(t * 1.7)  # magnifying glass
    d.line((lens_x - 30, 340, lens_x - 70, 398), fill=(120, 75, 45), width=18)
    d.ellipse((lens_x - 48, 262, lens_x + 48, 358), fill=(170, 225, 255, 110), outline=(215, 180, 90), width=12)
    return img.resize((size, size), Image.BILINEAR)


def paint_pals(frame, t):
    """The monkey peeks from below, then hangs upside down."""
    w, h = frame.size
    size = int(h * 0.34)

    def pop(a, b, at):  # 0 hidden, 1 fully out, with a little overshoot
        p = min(1.0, max(0.0, min((at - a) / 0.45, (b - at) / 0.3)))
        q = p - 1
        return 1 + 2.7 * q ** 3 + 1.7 * q ** 2 if p else 0.0

    at = t % 8
    out = pop(0.0, 3.8, at)
    if out:
        monkey = spider_monkey(size, t).rotate(12 * math.sin(t * 2), Image.BILINEAR, expand=True)
        frame.paste(monkey, (int(w * 0.6), int(h - monkey.height * 0.85 * out)), monkey)
    hang = pop(4.0, 7.8, at)
    if hang:
        monkey = spider_monkey(size, t).rotate(180 + 8 * math.sin(t * 3), Image.BILINEAR, expand=True)
        x, y = int(w * (0.24 + 0.04 * math.sin(t))), int(monkey.height * (hang * 0.88 - 1))
        frame.paste(monkey, (x, y), monkey)
        font = load_font("ariblk.ttf", max(10, int(h * 0.09)))
        ImageDraw.Draw(frame).text((x + monkey.width, y + monkey.height + h * 0.02 * math.sin(t * 6)),
                                   "?", font=font, fill=(255, 225, 90))


def control_boxes(w, h):
    """The player bar at the bottom middle. Each button is (x0, y0, x1, y1)."""
    u, cx, cy = h * 0.065, w / 2, h * 0.92
    def box(at, wide, tall):
        return (int(cx + (at - wide / 2) * u), int(cy - tall / 2 * u),
                int(cx + (at + wide / 2) * u), int(cy + tall / 2 * u))
    return {"play": box(0, 1.55, 1.55), "back": box(-1.55, 1.4, 0.8), "skip": box(1.55, 1.4, 0.8),
            "reggae": box(-3.1, 1.05, 0.72), "fast": box(-4.3, 1.05, 0.72),
            "search": box(3.0, 0.8, 0.8), "sooner": box(4.15, 1.05, 0.72),
            "later": box(5.3, 1.05, 0.72), "gear": box(-5.35, 0.8, 0.8),
            "lock": (int(cx - 5.9 * u), int(cy - 2.7 * u), int(cx - 1.9 * u), int(cy - 1.85 * u)),
            "tv": (int(cx - 5.9 * u), int(cy - 8.19 * u), int(cx - 1.9 * u), int(cy - 7.59 * u)),
            "words": (int(cx - 5.9 * u), int(cy - 7.51 * u), int(cx - 1.9 * u), int(cy - 6.91 * u)),
            "live": (int(cx - 5.9 * u), int(cy - 6.83 * u), int(cx - 1.9 * u), int(cy - 6.23 * u)),
            "scrub": (int(cx - 6 * u), int(cy - 1.8 * u), int(cx + 6 * u), int(cy - 1.06 * u)),
            **theme_rows(w, h)}


MENU_SWITCHES = {"tv": "TV mode", "words": "Word by word", "live": "Live wallpaper"}
THEME_NAMES = {"off": "tkplayer classic", "mono": "Monochrome", "album": "Album Colors",
               "black": "Black + Album Lyrics", "cover": "Album Cover"}


def theme_rows(w, h):
    """The theme choices in the gear menu, stacked above the lock button."""
    u, cx, cy = h * 0.065, w / 2, h * 0.92
    return {"theme_" + key: (int(cx - 5.9 * u), int(cy - (6.15 - n * 0.68) * u),
                             int(cx - 1.9 * u), int(cy - (5.55 - n * 0.68) * u))
            for n, key in enumerate(THEME_NAMES)}


# The four themes are ported to Python from HIDORAKAI002/spotify-wallpaper-sync
# (wallpaper.js and spotify_media.py). Their license:
#
# MIT License
#
# Copyright (c) 2026 Joseph Nikhil G (HIDORAKAI002)
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

@functools.lru_cache(maxsize=4)
def theme_palette(data, size):
    """(background, lyric color), picked the way their spotify_media.py does."""
    img = Image.frombytes("RGB", size, data).resize((48, 48)).quantize(8, Image.MEDIANCUT)
    pal = img.getpalette()
    found = []
    for count, k in sorted(img.getcolors(), reverse=True):
        h, l, s = colorsys.rgb_to_hls(*(c / 255 for c in pal[k * 3:k * 3 + 3]))
        found.append((h, l, s))
    dom_h, _, dom_s = found[0]
    vib_h, _, vib_s = max(found, key=lambda c: c[2] * (0.4 + 0.6 * (1 - abs(c[1] - 0.5))))
    bg_s = min(0.65, max(0.18, dom_s * 0.85)) if dom_s > 0.03 else 0.0
    lyr_s = min(0.95, max(0.45, vib_s * 1.15)) if vib_s > 0.03 else 0.0
    rgb = lambda h, l, s: tuple(round(c * 255) for c in colorsys.hls_to_rgb(h, l, s))
    return rgb(dom_h, 0.09, bg_s), rgb(vib_h, 0.74, lyr_s)


@functools.lru_cache(maxsize=4)
def theme_back(theme, w, h, data, size, bg, color):
    if theme in ("mono", "black"):
        return Image.new("RGB", (w, h))
    frame = Image.new("RGB", (w, h), bg)
    if theme == "cover" and data:  # blurred, more saturated, then darkened
        art = Image.frombytes("RGB", size, data).resize((1056, 1056), Image.LANCZOS)
        art = ImageEnhance.Color(art.filter(ImageFilter.GaussianBlur(22))).enhance(1.18)
        art = Image.blend(art.crop((48, 48, 1008, 1008)), Image.new("RGB", (960, 960), (6, 6, 10)), 0.52)
        side = max(w, h)
        frame.paste(art.resize((side, side), Image.BILINEAR), ((w - side) // 2, (h - side) // 2))
        return frame
    reach = int(max(w, h) * 0.65)  # soft wash of the lyric color in the middle
    mask = Image.radial_gradient("L").point(lambda v: int(0.22 * (255 - v))).resize((reach * 2, reach * 2))
    frame.paste(color, (w // 2 - reach, int(h * 0.48) - reach), mask)
    return frame


def theme_spot(i, w, h):
    """Where line i sits: a different part of the screen from the line before."""
    pick = random.Random(i)
    sector = (i * 5) % 6  # three columns, two rows
    mx, my = min(w * 0.25, max(170, w * 0.13)), min(h * 0.25, max(130, h * 0.16))
    x = mx + (w - 2 * mx) * (sector % 3 + 0.2 + 0.6 * pick.random()) / 3
    y = my + (h - 2 * my) * (sector // 3 + 0.2 + 0.6 * pick.random()) / 2
    return x, y


def comet(d, lines, i, w, h, pos, color, spot=None, off=None):
    """The shooting star that flies from line (or word) i-1 to i, and its fading trail."""
    if not 0 < i < len(lines):
        return
    arrive = lines[i][0]
    gap = max(0.24, arrive - lines[i - 1][0])
    begin = arrive - max(0.24, min(0.85, gap * 0.85))
    life = 3.8
    if pos < begin or pos - arrive > life:
        return
    off = off or round(min(44, max(22, min(w, h * 1.65) * 0.025)) * 0.68)
    spot = spot or (lambda k: theme_spot(k, w, h))
    (x0, y0), (x1, y1) = spot(i - 1), spot(i)
    y0, y1 = y0 - off, y1 - off
    bend = (-1 if i % 2 else 1) * (0.14 + i % 3 * 0.05)
    cx, cy = (x0 + x1) / 2 - (y1 - y0) * bend, (y0 + y1) / 2 + (x1 - x0) * bend

    def at(p):
        q = 1 - p
        return (q * q * x0 + 2 * q * p * cx + p * p * x1, q * q * y0 + 2 * q * p * cy + p * p * y1)

    def ease(p):
        return 1 - (1 - max(0.0, min(1.0, p))) ** 3

    def trail(a, b, strength, width):
        points = [at(a + (b - a) * k / 16) for k in range(17)]
        for k in range(16):
            f = (k + 1) / 16
            alpha = strength * (0.52 * f / 0.6 if f < 0.6 else 0.52 + 0.44 * (f - 0.6) / 0.4)
            d.line(points[k:k + 2], fill=color + (int(255 * alpha),), width=max(1, round(width)))

    def star(x, y, r, alpha):
        for grow, a in ((1.9, 0.24), (1.0, 1.0)):
            points = []
            for n in range(32):  # four points with inward curving sides
                c, s_ = math.cos(n * math.pi / 16), math.sin(n * math.pi / 16)
                points.append((x + r * grow * c ** 3, y + r * grow * s_ ** 3))
            d.polygon(points, fill=color + (int(255 * alpha * a),))

    scale = h / 1080
    if pos <= arrive:
        p = (pos - begin) / max(0.06, arrive - begin)
        head, tail = ease(p), ease(p - 0.28) * 0.36
        trail(tail, head, 0.24, 4.2 * scale)
        trail(tail, head, 1.0, 1.6 * scale)
        star(*at(head), 5.6 * scale * 1.4, 1.0)
    else:
        after = pos - arrive
        decay = max(0.0, 1 - after / life) ** 1.35
        trail(0.36 + (1 - decay) * 0.58, 1.0, decay * 0.96, (1.1 + 0.5 * decay) * scale)
        if after < 0.36:
            fade = 1 - after / 0.36
            star(x1, y1, 5.2 * scale * fade * 1.4, 0.9 * fade)


def theme_line(d, text, x, y, w, h, color, alpha, glow):
    px = int(min(44, max(22, min(w, h * 1.65) * 0.025)))
    font = load_font("seguibli.ttf" if song_font["file"] else "georgiai.ttf", px, text)
    rows = [""]
    for word in text.split():
        trial = (rows[-1] + " " + word).strip()
        if rows[-1] and font.getlength(trial) > w * 0.4:
            rows.append(word)
        else:
            rows[-1] = trial
    for n, row in enumerate(rows):
        wide = font.getlength(row)
        left = min(max(10, x - wide / 2), w - wide - 10)
        top = y + (n - len(rows) / 2) * px * 1.25
        if song_font["file"] == TROPI:  # white letters, thin black edge
            for dx, dy in ((-2, 0), (2, 0), (0, -2), (0, 2), (-1, -1), (1, -1), (-1, 1), (1, 1)):
                write(d, (left + dx, top + dy), row, font, (0, 0, 0, int(255 * alpha)))
            write(d, (left, top), row, font, (255, 255, 255, int(255 * alpha)))
            continue
        if black_letters():  # black letters, thin white edge
            for dx, dy in ((-2, 0), (2, 0), (0, -2), (0, 2), (-1, -1), (1, -1), (-1, 1), (1, 1)):
                write(d, (left + dx, top + dy), row, font, (255, 255, 255, int(255 * alpha)))
            heavy = ((1, 0), (0, 1), (1, 1)) if song_font["file"] in NINETIES_FONTS else ()
            for dx, dy in ((0, 0),) + heavy:  # thicker lines for hollow graffiti
                write(d, (left + dx, top + dy), row, font, (0, 0, 0, int(255 * alpha)))
            continue
        if song_font["file"]:
            write(d, (left + 2, top + 3), row, font, (0, 0, 0, int(190 * alpha)))
        if glow:  # their faint offset copy under colored lyrics
            write(d, (left, top + 1.5), row, font, color + (int(255 * alpha * 0.18),))
        write(d, (left, top), row, font, color + (int(255 * alpha),))


cover_cache = {}


def cover_data(cover):
    """The cover as (bytes, size), converted once instead of on every frame."""
    old = cover_cache.get("last")
    if not old or old[0] is not cover:
        art = cover.convert("RGB")
        old = cover_cache["last"] = (cover, art.tobytes(), art.size)
    return old[1], old[2]


def paint_theme(theme, cover, lines, i, w, h, pos):
    data = size = None
    bg, color = (6, 6, 10), (255, 255, 255)
    if cover:
        data, size = cover_data(cover)
        bg, color = theme_palette(data, size)
    if theme == "mono":
        color = (255, 255, 255)
    frame = theme_back(theme, w, h, data, size, bg, color).copy()
    d = ImageDraw.Draw(frame, "RGBA")
    for k in range(max(1, i - 3), i + 2):  # recent trails, and the one on its way
        comet(d, lines, k, w, h, pos, color)
    glow = theme != "mono"
    age = pos - lines[i][0] if 0 <= i < len(lines) else 1.0
    if 0 < i < len(lines) and age < 0.48:  # the old line fades out
        old = lines[i - 1][1].replace("\xa0", " ")
        theme_line(d, old, *theme_spot(i - 1, w, h), w, h, color, 1 - age / 0.48, glow)
    text = (lines[i][1] if 0 <= i < len(lines) else "") or "\u266a"
    theme_line(d, text.replace("\xa0", " "), *theme_spot(max(i, 0), w, h), w, h, color,
               min(1.0, max(0.0, age / 0.25)), glow)
    return frame


# Word-by-word mode, also ported from the repository above (lyrics_engine.py
# for the timing, wallpaper.js for the look), under the same license.
def word_timeline(lines, taps=None, shift=0.0):
    """(start, end, word) for the whole song. LRCLIB times lines, so each word's
    time is estimated from its length and punctuation. Tapped lines use the taps."""
    out = []
    for n, (start, text) in enumerate(lines):
        tokens = text.replace("\xa0", " ").split()
        if not tokens:
            continue
        after = lines[n + 1][0] if n + 1 < len(lines) else start + 4
        gap = max(0.4, after - start)
        sung = min(gap * 0.88, max(1.1, len(" ".join(tokens)) * 0.068 + 0.35))
        speak = [max(2.0, len(re.sub(r"[^\w]", "", t)) + 1.2) for t in tokens]
        breath = [4.8 if t.endswith((".", "!", "?")) else
                  2.8 if t.endswith((",", ";", ":", "\u2014", "-")) else 0.4 for t in tokens]
        share = sung / (sum(speak) + sum(breath))
        tapped = (taps or {}).get(str(n))
        when = start
        for k, token in enumerate(tokens):
            long = max(0.18, speak[k] * share)
            if tapped:
                when = shift + (tapped[k] if k < len(tapped)
                                else tapped[-1] + 0.15 * (k - len(tapped) + 1))
            out.append((when, when + long, token))
            when += (speak[k] + breath[k]) * share
    return sorted(out, key=lambda word: word[0])


@functools.lru_cache(maxsize=4)
def word_spots(count, w, h):
    """A place for every word, away from the seven before it."""
    spots = []
    near = min(w, h) * 0.23
    mx, top, bottom = w * 0.13, h * 0.17, h * 0.75
    for k in range(count):
        rng = random.Random(k)
        def score(at):
            x, y = at
            value = rng.random() * 26
            for age, (ox, oy) in enumerate(reversed(spots[-7:])):
                # words are wider than tall, so count vertical distance double
                gap = math.hypot(x - ox, (y - oy) * 2)
                value -= max(0, near * 1.3 - gap) * (5 if age < 3 else 3)
            if spots:  # a comfortable jump from the last word
                jump = math.hypot(x - spots[-1][0], y - spots[-1][1])
                value += 160 if near <= jump <= max(w, h) * 0.5 else 0
            if x < h * 0.36 and y > h * 0.66:  # the album cover sits here
                value -= 600
            return value
        spots.append(max(((rng.uniform(mx, w - mx), rng.uniform(top, bottom))
                          for _ in range(40)), key=score))
    return spots


def star_point(d, x, y, r, alpha):
    """The small four-point star above the word being sung."""
    for grow, strength in ((1.9, 0.24), (1.0, 1.0)):
        points = [(x + r * grow * math.cos(n * math.pi / 16) ** 3,
                   y + r * grow * math.sin(n * math.pi / 16) ** 3) for n in range(32)]
        d.polygon(points, fill=(255, 190, 100, int(255 * alpha * strength)))


def paint_words(theme, cover, words, w, h, pos, t, frame=None, first=0):
    """Words pop up one at a time, a shooting star leading to each. Seven stay.
    Classic mode passes its own frame, and the first word of its section."""
    candy = frame is not None or theme == "off" or theme not in THEME_NAMES
    data = size = None
    bg, color = (6, 6, 10), (255, 255, 255)
    if cover:
        data, size = cover_data(cover)
        bg, color = theme_palette(data, size)
    if theme in ("off", "mono"):
        color = (255, 255, 255)
    if frame is not None:  # woven into classic: draw over its own background
        color = (255, 255, 255)
    elif theme == "off" or theme not in THEME_NAMES:  # classic: keep a moving backdrop
        frame = blurred_backdrop(cover, w, h, t).copy()
    else:
        frame = theme_back(theme, w, h, data, size, bg, color).copy()
    d = ImageDraw.Draw(frame, "RGBA")
    if song_font["file"]:
        px = int(min(98, max(46, min(w, h * 1.65) * 0.055)))
    else:
        px = int(min(82, max(38, min(w, h * 1.65) * 0.045)))
    spots = word_spots(len(words), w, h)
    k = sum(1 for start, _, _ in words if start <= pos) - 1
    for j in range(max(first + 1, k - 3), min(len(words), k + 2)):
        comet(d, words, j, w, h, pos, color, spots.__getitem__, round(px * 0.68))
    if k < first:
        write(d, (w / 2 - px / 3, h / 2), "\u266a", load_font("georgiai.ttf", px, "\u266a"),
              color + (170,))
    for j in range(max(first, k - 7), k + 1):  # the eighth is the one fading out
        start, end, text = words[j]
        enter = min(1.0, (pos - start) / 0.46)
        alpha = 1 - (1 - enter) ** 3
        kept = 1.0  # falls to 0 as the word is pushed out
        if j + 7 <= k:
            kept = max(0.0, 1 - (pos - words[j + 7][0]) / 0.4) ** 1.4
        alpha *= kept
        alpha *= max(0.0, min(1.0, (max(end + 7.5, start + 8) - pos) / 1.0)) ** 1.35
        if alpha <= 0.01:
            continue
        size_px = int(px * (1.22 if pos < end else 1.0))
        own = bool(song_font["file"]) or (logo_song["on"] and is_stussy(text))
        face = "seguibli.ttf" if own else "georgiai.ttf"
        pick = load_font if own else cached_font  # Georgia, not the default font
        wide = pick(face, size_px, text).getlength(text)
        if wide > w * 0.7:
            size_px = int(size_px * w * 0.7 / wide)
            wide = pick(face, size_px, text).getlength(text)
        x, y = spots[j]
        left = min(max(10, x - wide / 2), w - wide - 10)
        lift = (1 - enter) ** 3 * px * 0.35 - (1 - kept) * 12
        lift += math.sin((pos - start) * 2.1 + j * 0.9) * 2.5
        top = y - size_px / 2 + lift
        if pos < end:
            star_point(d, x, y - round(px * 0.68), 8 * h / 1080, alpha)
        if not own:
            font = pick(face, size_px, text)
            write(d, (left + 2, top + 2), text, font, (0, 0, 0, int(150 * alpha)))
            write(d, (left, top), text, font, color + (int(255 * alpha),))
            continue
        img, pad = pop_word(text, size_px, vivid(color, text) if candy else color)
        fade = img.getchannel("A")
        if alpha < 0.99:
            fade = fade.point(lambda v: int(v * alpha))
        frame.paste(img, (int(left - pad), int(top + size_px * 0.2 - pad)), fade)
    return frame


# classic mode: lines 3, 4 and 5 of every 9 are shown word by word
WOVEN_LINES = (2, 3, 4)


def over_bar(x, y, w, h, menu):
    """Is the cursor where the bar (or its open gear menu) is?"""
    u = h * 0.065
    inside = abs(x - w / 2) <= 6.4 * u and h * 0.92 - 1.85 * u <= y <= h
    x0, _, x1, _ = control_boxes(w, h)["lock"]
    y0 = control_boxes(w, h)["tv"][1]
    return inside or (menu and x0 <= x <= x1 and y0 <= y <= h * 0.92)


@functools.lru_cache(maxsize=8)
def player_bar(w, h, playing, reggae, fast):
    """Drawn at three times the size and shrunk, so the curves are smooth."""
    k, u, white = 3, h * 0.065, (255, 255, 255, 255)
    left, top = int(w / 2 - u * 6.2), int(h * 0.92 - u * 0.95)
    size = (int(u * 12.4), int(u * 1.9))
    img = Image.new("RGBA", (size[0] * k, size[1] * k))

    def layer(paint):
        over = Image.new("RGBA", img.size)
        paint(ImageDraw.Draw(over))
        img.alpha_composite(over)

    def at(box):
        return [(box[0] - left) * k, (box[1] - top) * k, (box[2] - left) * k, (box[3] - top) * k]

    boxes = control_boxes(w, h)
    mid, half, big = img.height / 2, u * 0.6 * k, u * 0.92 * k
    cx = img.width / 2
    # the long pill, with the raised circle around play
    layer(lambda d: (d.rounded_rectangle((0, mid - half, img.width - 1, mid + half), radius=half,
                                         fill=(38, 38, 46, 232)),
                     d.ellipse((cx - big, mid - big, cx + big, mid + big), fill=(38, 38, 46, 255))))
    layer(lambda d: d.rounded_rectangle((half * 0.4, mid - half + k * 2, img.width - half * 0.4,
                                         mid - half * 0.2), radius=half * 0.4, fill=(255, 255, 255, 16)))
    # the darker capsule behind back and skip
    cap = at((boxes["back"][0], boxes["back"][1], boxes["skip"][2], boxes["skip"][3]))
    layer(lambda d: d.rounded_rectangle(cap, radius=(cap[3] - cap[1]) / 2, fill=(14, 14, 20, 255),
                                        outline=(90, 200, 235, 110), width=k))
    x0, y0, x1, y1 = at(boxes["play"])
    for grow, alpha in ((0.13, 35), (0.08, 70), (0.04, 130)):  # blue glow
        g = (x1 - x0) * grow
        layer(lambda d: d.ellipse((x0 - g, y0 - g, x1 + g, y1 + g), fill=(70, 200, 255, alpha)))
    layer(lambda d: d.ellipse((x0, y0, x1, y1), fill=(30, 85, 195, 255),
                              outline=(150, 220, 255, 255), width=2 * k))
    layer(lambda d: d.ellipse((x0 + (x1 - x0) * 0.17, y0 + (y1 - y0) * 0.07,
                               x1 - (x1 - x0) * 0.17, y0 + (y1 - y0) * 0.47), fill=(255, 255, 255, 50)))

    d = ImageDraw.Draw(img)
    for name, box in boxes.items():
        a0, b0, a1, b1 = at(box)
        x, y, r = (a0 + a1) / 2, (b0 + b1) / 2, u * k * 0.17
        if name in ("lock", "scrub") or name in MENU_SWITCHES or name.startswith("theme_"):  # drawn elsewhere
            continue
        if name == "gear":
            d.ellipse((a0, b0, a1, b1), fill=(70, 70, 82, 255))
            for n in range(8):  # teeth
                c, sn = math.cos(n * math.pi / 4), math.sin(n * math.pi / 4)
                d.line((x + c * r * 0.6, y + sn * r * 0.6, x + c * r * 1.35, y + sn * r * 1.35),
                       fill=white, width=int(r * 0.42))
            d.ellipse((x - r, y - r, x + r, y + r), fill=white)
            d.ellipse((x - r * 0.42, y - r * 0.42, x + r * 0.42, y + r * 0.42), fill=(70, 70, 82, 255))
        elif name == "play" and playing:
            for side in (-1, 1):
                d.rounded_rectangle((x + side * r * 0.8 - r * 0.38, y - r * 1.45,
                                     x + side * r * 0.8 + r * 0.38, y + r * 1.45), radius=r * 0.3, fill=white)
        elif name == "play":
            d.polygon([(x - r, y - r * 1.5), (x - r, y + r * 1.5), (x + r * 1.6, y)], fill=white)
        elif name in ("back", "skip"):
            way = 1 if name == "skip" else -1
            for start in (-1.2, -0.1):
                d.polygon([(x + way * start * r, y - r), (x + way * start * r, y + r),
                           (x + way * (start + 1.1) * r, y)], fill=white)
            d.rectangle(sorted_box(x + way * r, y - r, x + way * r * 1.35, y + r), fill=white)
        elif name == "search":
            d.ellipse((a0, b0, a1, b1), fill=(70, 70, 82, 255))
            d.ellipse((x - r, y - r, x + r * 0.55, y + r * 0.55), outline=white, width=int(r * 0.28))
            d.line((x + r * 0.35, y + r * 0.35, x + r * 1.05, y + r * 1.05), fill=white, width=int(r * 0.34))
        else:
            on = (name == "reggae" and reggae) or (name == "fast" and fast)
            d.rounded_rectangle((a0, b0, a1, b1), radius=(b1 - b0) / 3,
                                fill=(35, 165, 90, 255) if on else (70, 70, 82, 255))
            label = {"reggae": "Reggae", "fast": "Fast", "sooner": "Sooner", "later": "Later"}[name]
            d.text((x, y), label, font=load_font("seguisb.ttf", max(8, int(u * k * 0.24))),
                   anchor="mm", fill=white)
    return img.resize(size, Image.LANCZOS), (left, top)


def draw_controls(frame, playing, reggae, fast=False, menu=False, locked=False, theme="off",
                  words=False, live=True, tv=False):
    bar, where = player_bar(frame.width, frame.height, bool(playing), bool(reggae), bool(fast))
    frame.paste(bar, where, bar)
    if not menu:
        return
    d = ImageDraw.Draw(frame)
    for name, box in theme_rows(frame.width, frame.height).items():
        key = name[6:]
        d.rounded_rectangle(box, radius=(box[3] - box[1]) // 3,
                            fill=(30, 85, 195) if key == theme else (38, 38, 46))
        d.text((box[0] + (box[3] - box[1]) * 0.5, (box[1] + box[3]) / 2), THEME_NAMES[key],
               font=load_font("seguisb.ttf", max(8, int((box[3] - box[1]) * 0.45))),
               anchor="lm", fill=(255, 255, 255))
    boxes = control_boxes(frame.width, frame.height)
    for name, on in (("tv", tv), ("words", words), ("live", live)):
        x0, y0, x1, y1 = boxes[name]
        d.rounded_rectangle((x0, y0, x1, y1), radius=(y1 - y0) // 3,
                            fill=(30, 85, 195) if on else (38, 38, 46))
        d.text((x0 + (y1 - y0) * 0.5, (y0 + y1) / 2),
               MENU_SWITCHES[name] + (": On" if on else ": Off"),
               font=load_font("seguisb.ttf", max(8, int((y1 - y0) * 0.45))),
               anchor="lm", fill=(255, 255, 255))
    x0, y0, x1, y1 = boxes["lock"]
    tall = y1 - y0
    d.rounded_rectangle((x0, y0, x1, y1), radius=tall // 3,
                        fill=(30, 85, 195) if locked else (38, 38, 46))
    x, y, r = x0 + tall * 0.6, y0 + tall * 0.55, tall * 0.18  # padlock
    lift = 0 if locked else r * 0.7  # the shackle lifts when unlocked
    d.arc((x - r * 0.7, y - r * 1.8 - lift, x + r * 0.7, y - r * 0.2 - lift), 180, 360,
          fill=(255, 255, 255), width=max(2, int(r * 0.35)))
    d.line((x - r * 0.62, y - r - lift, x - r * 0.62, y), fill=(255, 255, 255), width=max(2, int(r * 0.35)))
    if locked:  # both sides of the shackle reach the body
        d.line((x + r * 0.62, y - r, x + r * 0.62, y), fill=(255, 255, 255), width=max(2, int(r * 0.35)))
    d.rounded_rectangle((x - r, y - r * 0.3, x + r, y + r * 1.2), radius=r * 0.3, fill=(255, 255, 255))
    d.text((x0 + tall * 1.15, y0 + tall / 2), "Lock control bar: " + ("On" if locked else "Off"),
           font=load_font("seguisb.ttf", max(8, int(tall * 0.34))), anchor="lm", fill=(255, 255, 255))


def sorted_box(x0, y0, x1, y1):
    return (min(x0, x1), y0, max(x0, x1), y1)


def watch_desktop_clicks(clicked, dragged, released, own_window):
    """The desktop icon layer sits over the wallpaper and takes its clicks,
    so watch the mouse and react to clicks on empty desktop."""
    u = ctypes.windll.user32
    u.WindowFromPoint.argtypes = [wintypes.POINT]
    u.WindowFromPoint.restype = wintypes.HWND
    main_button = 2 if u.GetSystemMetrics(23) else 1  # left-handed mouse setting
    was_down = holding = False
    while True:
        down = bool(u.GetAsyncKeyState(main_button) & 0x8000)
        if down and not was_down:
            point = wintypes.POINT()
            u.GetCursorPos(ctypes.byref(point))
            under = u.WindowFromPoint(point)
            name = ctypes.create_unicode_buffer(64)
            u.GetClassNameW(wintypes.HWND(under), name, 64)
            if under == own_window or name.value in (
                    "SysListView32", "SHELLDLL_DefView", "WorkerW", "Progman"):
                clicked(point.x, point.y)
                holding = True
        elif down and holding:
            point = wintypes.POINT()
            u.GetCursorPos(ctypes.byref(point))
            dragged(point.x, point.y)
        elif not down and holding:
            holding = False
            released()
        was_down = down
        time.sleep(0.02)


# Space, Left arrow, Right arrow
PLAYER_KEYS = {0x20: "try_toggle_play_pause_async", 0x25: "try_skip_previous_async",
               0x27: "try_skip_next_async"}


def typing_on_desktop(u):
    """Is a name being typed, such as when renaming a desktop icon?"""
    class Focus(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("flags", wintypes.DWORD),
                    ("active", wintypes.HWND), ("focus", wintypes.HWND),
                    ("capture", wintypes.HWND), ("menu", wintypes.HWND),
                    ("moving", wintypes.HWND), ("caret", wintypes.HWND),
                    ("rect", wintypes.RECT)]
    info = Focus(size=ctypes.sizeof(Focus))
    if not u.GetGUIThreadInfo(0, ctypes.byref(info)):
        return False
    name = ctypes.create_unicode_buffer(64)
    u.GetClassNameW(wintypes.HWND(info.focus), name, 64)
    return name.value == "Edit"


def watch_keys(closing):
    """The wallpaper never has keyboard focus, so catch Alt+F4, Space and the
    arrows while the desktop is in front. Other programs still get their keys."""
    u = ctypes.windll.user32
    result = ctypes.c_ssize_t
    hook_type = ctypes.WINFUNCTYPE(result, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM)
    u.SetWindowsHookExW.argtypes = [ctypes.c_int, hook_type, wintypes.HINSTANCE, wintypes.DWORD]
    u.SetWindowsHookExW.restype = wintypes.HHOOK
    u.CallNextHookEx.argtypes = [wintypes.HHOOK, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM]
    u.CallNextHookEx.restype = result
    u.GetForegroundWindow.restype = wintypes.HWND

    u.GetAsyncKeyState.restype = ctypes.c_short
    held = set()  # so holding a key down only counts once

    def on_desktop():
        name = ctypes.create_unicode_buffer(64)
        u.GetClassNameW(wintypes.HWND(u.GetForegroundWindow()), name, 64)
        return name.value in ("Progman", "WorkerW")

    def key(code, message, data):
        if code == 0:
            info = ctypes.cast(data, ctypes.POINTER(wintypes.DWORD))
            pressed = info[0]
            if pressed in PLAYER_KEYS:
                if message in (0x101, 0x105):  # key let go
                    held.discard(pressed)
                elif (message == 0x100 and on_desktop() and not typing_on_desktop(u)
                      # leave shortcuts alone: Shift, Ctrl, Alt, Windows keys
                      and not any(u.GetAsyncKeyState(k) & 0x8000
                                  for k in (0x10, 0x11, 0x12, 0x5B, 0x5C))):
                    if pressed not in held:
                        held.add(pressed)
                        send_media(PLAYER_KEYS[pressed])
                    return 1  # so the desktop icons don't react too
        if code == 0 and message in (0x100, 0x104):  # key pressed
            info = ctypes.cast(data, ctypes.POINTER(wintypes.DWORD))
            if info[0] == 0x73 and info[2] & 0x20:  # F4 with Alt held
                if on_desktop():
                    closing.set()
                    return 1  # stops the Windows shut down box
        return u.CallNextHookEx(None, code, message, data)

    callback = hook_type(key)
    kernel = ctypes.windll.kernel32
    kernel.GetModuleHandleW.restype = wintypes.HMODULE
    if not u.SetWindowsHookExW(13, callback, kernel.GetModuleHandleW(None), 0):
        print("Keyboard controls unavailable.")
        return
    msg = wintypes.MSG()
    while u.GetMessageW(ctypes.byref(msg), None, 0, 0) > 0:
        pass


instance = {}


def already_running():
    instance["lock"] = ctypes.windll.kernel32.CreateMutexW(None, False, "LyricWallpaper")
    return ctypes.windll.kernel32.GetLastError() == 183


# ---------------- extra styles ----------------
# ---------------- clean rise: whole words glide up and fade in ----------------
ACCENTS = [(255, 214, 40), (120, 255, 190), (150, 190, 255), (255, 140, 190)]


def clean_words(line, start, end, w, h, accent):
    """A centered block of text. The key word takes the accent color and a rule."""
    words = split_words(line)
    star = key_word(words)
    px = int(h * 0.11)
    for _ in range(6):  # shrink until it fits in three rows
        font = load_font("seguibl.ttf", px, line)
        space = font.getlength(" ")
        rows, width = [[]], 0
        for k, word in enumerate(words):
            wide = font.getlength(word)
            if rows[-1] and width + space + wide > w * 0.72:
                rows.append([])
                width = 0
            width += (space if rows[-1] else 0) + wide
            rows[-1].append((k, word, wide))
        if len(rows) <= 3 and all(wide <= w * 0.8 for row in rows for _, _, wide in row):
            break
        px = max(10, int(px * 0.85))
    step = min(0.32, (end - start) * 0.65 / max(len(words), 1))
    out = []
    for r, row in enumerate(rows):
        x = w / 2 - (sum(item[2] for item in row) + space * (len(row) - 1)) / 2
        y = h * 0.5 + (r - (len(rows) - 1) / 2) * px * 1.3
        for k, word, wide in row:
            if not (custom_lettering() or logo_for(word, font, px)):
                color = accent if k == star else (250, 248, 245)
                face = font
                if k == star and os.path.exists(WATER):
                    face = load_font(WATER, px, word)
                    if face.getlength(word) > wide:  # stay inside the space given
                        face = load_font(WATER, max(8, int(px * wide / face.getlength(word))), word)
                img = Image.new("RGBA", (int(wide) + px // 2, int(px * 1.7)), color + (0,))
                d = ImageDraw.Draw(img)
                write(d, (px // 4, px // 6), word, face, color + (255,))
                if k == star:
                    d.rectangle((px // 4, int(px * 1.48), px // 4 + int(wide),
                                 int(px * 1.56)), fill=color + (255,))
                out.append((start + k * step, img, int(x - px // 4), int(y - img.height / 2)))
                x += wide + space
                continue
            color = accent if k == star else vivid((255, 255, 255), word)
            img, pad = pop_art(word, font, px, color)
            if k == star and not plain_letters() and not img.info.get("logo"):
                ImageDraw.Draw(img).rectangle(
                    (pad, img.height - pad * 0.55, pad + int(wide), img.height - pad * 0.3),
                    fill=color + (255,))
            out.append((start + k * step, img, int(x - pad), int(y - img.height / 2)))
            x += wide + space
    return out


def paint_clean(frame, words, pos):
    for when, img, x, y in words:
        p = min(1.0, max(0.0, (pos - when) / 0.35))
        if p <= 0:
            continue
        ease = 1 - (1 - p) ** 3
        mask = img.getchannel("A")
        if p < 1:
            mask = mask.point(lambda v: int(v * ease))
        frame.paste(img, (x, int(y + (1 - ease) * img.height * 0.25)), mask)


# ---------------- 3D: the same words, moved in perspective ----------------
STYLES_3D = ("flip", "orbit", "door", "carousel", "depth", "clean")


def thick(img):
    """Give a word a solid side by stacking darker copies behind it."""
    if plain_letters():  # no gray 3D side on these words
        return img
    if "thick" not in img.info:
        deep = max(3, img.height // 22)
        side = img.point(lambda v: v * 2 // 5)
        side.putalpha(img.getchannel("A"))
        out = Image.new("RGBA", (img.width + deep, img.height + deep))
        for k in range(deep, 0, -1):
            out.alpha_composite(side, (k, k))
        out.alpha_composite(img, (0, 0))
        img.info["thick"] = out
    return img.info["thick"]


def tilt(img, rx, ry, z, hinge):
    """Turn a picture in 3D. Returns it with the offset of its top left corner."""
    w, h = img.size
    pivot = -w / 2 if hinge else 0.0  # a door swings on its left edge
    camera = max(w, h) * 2.2
    corners = []
    for x, y in ((-w / 2, -h / 2), (w / 2, -h / 2), (w / 2, h / 2), (-w / 2, h / 2)):
        x -= pivot
        y, depth = y * math.cos(rx), y * math.sin(rx)
        x, depth = x * math.cos(ry), depth + x * math.sin(ry)
        scale = camera / max(camera * 0.2, camera + depth + z * camera)
        corners.append(((x + pivot) * scale, y * scale))
    left, top = min(c[0] for c in corners), min(c[1] for c in corners)
    size = (max(1, int(max(c[0] for c in corners) - left)),
            max(1, int(max(c[1] for c in corners) - top)))
    rows, values = [], []  # solve for the mapping from screen back to the word
    for (cx, cy), (u, v) in zip(corners, ((0, 0), (w, 0), (w, h), (0, h))):
        X, Y = cx - left, cy - top
        rows += [[X, Y, 1, 0, 0, 0, -u * X, -u * Y], [0, 0, 0, X, Y, 1, -v * X, -v * Y]]
        values += [u, v]
    try:
        coefficients = np.linalg.solve(np.array(rows, float), np.array(values, float))
    except np.linalg.LinAlgError:  # edge-on: nothing to see
        return None, 0, 0
    return (img.transform(size, Image.PERSPECTIVE, tuple(coefficients), Image.BILINEAR),
            left, top)


def paint_orbit(frame, words, pos):
    """The whole line floats in space while the camera swings around it."""
    now = [item for item in words if item[0] <= pos]
    if not now:
        return
    left = min(x for _, _, x, _ in words)
    top = min(y for _, _, _, y in words)
    right = max(x + thick(img).width for _, img, x, _ in words)
    bottom = max(y + thick(img).height for _, img, _, y in words)
    block = Image.new("RGBA", (right - left, bottom - top))
    for when, img, x, y in now:
        solid = thick(img)
        fade = min(1.0, (pos - when) / 0.25)
        if fade < 1:
            solid = solid.copy()
            solid.putalpha(solid.getchannel("A").point(lambda v: int(v * fade)))
        block.alpha_composite(solid, (x - left, y - top))
    age = pos - words[0][0]
    moved, dx, dy = tilt(block, 0.22 * math.sin(age * 1.3), 0.45 * math.cos(age * 0.9), 0, False)
    if moved is not None:
        frame.paste(moved, (int((left + right) / 2 + dx), int((top + bottom) / 2 + dy)), moved)


def paint_carousel(frame, words, pos):
    """Words ride a ring; the one being sung swings round to the front."""
    k = sum(1 for item in words if item[0] <= pos) - 1
    if k < 0:
        return
    turn = min(1.0, (pos - words[k][0]) / 0.25)
    front = k - (1 - turn) ** 3 if k else 0.0
    w, h = frame.size
    radius = w * 0.34
    ring = []
    for i, (_, img, _, _) in enumerate(words):
        angle = (i - front) * 0.8
        if abs(angle) < 2.0:
            ring.append((radius * (1 - math.cos(angle)), angle, img))
    for z, angle, img in sorted(ring, key=lambda item: -item[0]):  # farthest first
        solid = thick(img)
        size = 1.7 * w * 0.9 / (w * 0.9 + z)
        size = min(size, w * 0.55 / solid.width)  # long words still fit
        solid = solid.resize((max(1, int(solid.width * size)), max(1, int(solid.height * size))),
                             Image.BILINEAR)
        moved, dx, dy = tilt(solid, 0, angle * 0.7, 0, False)
        if moved is None:
            continue
        strength = max(0.12, 1 - abs(angle) * 0.6)
        mask = moved.getchannel("A").point(lambda v: int(v * strength))
        x = w / 2 + radius * math.sin(angle) * 1.25 + dx
        y = h / 2 - z * 0.25 + dy
        frame.paste(moved, (int(x), int(y)), mask)


def paint_3d(frame, kind, words, pos):
    if kind == "orbit":
        paint_orbit(frame, words, pos)
        return
    if kind == "carousel":
        # too quick to read one at a time: show the whole line instead
        quick = len(words) > 1 and words[1][0] - words[0][0] < 0.3
        (paint_orbit if quick else paint_carousel)(frame, words, pos)
        return
    if kind == "clean":
        paint_clean(frame, words, pos)
        return
    for when, img, x, y in words:
        p = min(1.0, max(0.0, (pos - when) / 0.4))
        if p <= 0:
            continue
        left_over = (1 - p) ** 3
        solid = thick(img)
        cx, cy = x + solid.width / 2, y + solid.height / 2
        if p >= 1:
            frame.paste(solid, (x, y), solid)
            continue
        turn = left_over * math.pi * 0.48
        moved, left, top = tilt(solid, -turn if kind == "flip" else 0,
                                turn if kind == "door" else 0,
                                left_over * 3 if kind == "depth" else 0, kind == "door")
        if moved is None:
            continue
        mask = moved.getchannel("A").point(lambda v: int(v * min(1.0, p * 3)))
        frame.paste(moved, (int(cx + left), int(cy + top)), mask)


# ---------------- Super Rich Kids: the white line ----------------
def is_white_line(title, line):
    line = line.replace("\xa0", " ")
    return "super rich kids" in title.lower() and bool(re.search(r"white\s*lines?", line, re.I))


def snort_words(line, start, end, w, h):
    """Turn the lyric into a long row of powder grains."""
    text = line.replace("\xa0", " ").strip()
    px = int(h * 0.15)
    font = cached_font("impact.ttf", px, text)
    wide = font.getlength(text)
    if wide > w * 0.82:
        px = max(10, int(px * w * 0.82 / wide))
        font = cached_font("impact.ttf", px, text)
        wide = font.getlength(text)
    mask = Image.new("L", (int(wide) + px, int(px * 1.6)))
    write(ImageDraw.Draw(mask), (px // 2, px // 6), text, font, 255)
    step = max(3, h // 220)
    ys, xs = np.nonzero(np.array(mask)[::step, ::step] > 100)
    rng = np.random.default_rng(5)
    x = xs * step + (w - mask.width) / 2 + rng.uniform(-1.5, 1.5, len(xs))
    y = ys * step + h * 0.55 + rng.uniform(-1.5, 1.5, len(ys))
    if not len(x):
        return None
    length = min(5.0, max(1.5, end - start))
    return {"x": x, "y": y, "shade": rng.integers(205, 256, len(x)), "size": step,
            "start": start, "length": length}


def paint_snort(frame, snort, pos):
    w, h = frame.size
    x, y, size = snort["x"], snort["y"], snort["size"]
    t, length = pos - snort["start"], snort["length"]
    if t < 0:
        return
    laid = min(1.0, t / (length * 0.2))  # the line is laid out, left to right
    begin, sweep = length * 0.32, length * 0.6
    left, right, low = x.min(), x.max(), y.max()
    reach = h * 0.07

    def nozzle(when):
        along = np.clip((when - begin) / sweep, 0, 1)
        return left - reach + along * (right - left + reach * 2)

    # each grain lets go just as the tube reaches it
    lets_go = begin + (x - left) / (right - left + reach * 2) * sweep
    q = np.clip((t - lets_go) / 0.22, 0, 1)
    tip_x, tip_y = float(nozzle(t)), float(low - h * 0.05)
    gx = x + (tip_x - x) * q ** 2
    gy = y + (tip_y - y) * q ** 3
    seen = (q < 1) & (x <= left + laid * (right - left) + 1)
    d = ImageDraw.Draw(frame)
    for a, b, c, pulled in zip(gx[seen].tolist(), gy[seen].tolist(),
                               snort["shade"][seen].tolist(), q[seen].tolist()):
        r = size * 0.75 * (1 - 0.5 * pulled)
        d.rectangle((a - r, b - r, a + r, b + r), fill=(c, c, c))

    # the tube drops in, sweeps along the line, then lifts away
    arrive = min(1.0, max(0.0, (t - begin * 0.5) / (begin * 0.5)))
    leave = max(0.0, (t - begin - sweep - 0.25) / 0.4)
    if arrive <= 0 or leave >= 1:
        return
    lift = h * ((1 - arrive) ** 2 + leave ** 2)
    ax, ay = tip_x, tip_y - lift
    bx, by = ax + h * 0.22, ay - h * 0.42
    half = h * 0.032
    ox, oy = half * 0.886, half * 0.464  # across the tube
    d.polygon([(ax - ox, ay - oy), (bx - ox, by - oy), (bx + ox, by + oy), (ax + ox, ay + oy)],
              fill=(120, 165, 120), outline=(35, 70, 45), width=max(2, h // 300))
    for k in (-0.45, 0.35):  # creases in the rolled bill
        d.line((ax + ox * k, ay + oy * k, bx + ox * k, by + oy * k),
               fill=(190, 220, 180), width=max(1, h // 400))
    for cx, cy, fill in ((ax, ay, (40, 55, 42)), (bx, by, (20, 30, 22))):
        d.ellipse((cx - half, cy - half * 0.6, cx + half, cy + half * 0.6),
                  fill=fill, outline=(190, 220, 180), width=max(1, h // 400))
    if begin < t < begin + sweep + 0.2:  # lumps travelling up the tube
        for k in range(3):
            up = (t * 3 + k / 3) % 1
            cx, cy = ax + (bx - ax) * up, ay + (by - ay) * up
            r = half * 0.45
            d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=(245, 245, 245))


# ---------------- Upside Down: the whole window flips ----------------
def is_flip_line(track, line):
    words = " ".join(re.findall(r"[a-z]+", line.lower()))
    return is_upside_down(track) and "whole thing upside down" in words


def flip_time(line, start, end, times, shift):
    """When "upside" is sung: your tapped time if there is one, else a guess."""
    words = line.lower().split()
    k = next((n for n, word in enumerate(words) if "upside" in word), 0)
    if k < len(times or []):
        return times[k] + shift
    sung = min(end - start, 0.45 * len(words))  # leaves out any pause after the line
    return start + sung * k / max(len(words), 1)


# ---------------- Stuck in the Middle: the text conversation ----------------
def chat_messages(track, lines, i):
    """The bubbles so far as (mine, text, time), or None outside the conversation."""
    artist, name = track or ("", "")
    if "tai verdes" not in artist.lower() or "stuck in the middle" not in name.lower():
        return None
    chat, mine = [], False
    for k, (start, text) in enumerate(lines[:i + 1]):
        text = re.sub(r"\([^)]*\)?", "", text).strip()  # drop the (echoes)
        low = text.lower()
        if not chat and not re.search(r"\b(player|exclusive)\b", low):
            continue
        said = re.match(r"\W*(i|she) said\b[\s,:]*", low)
        if said:
            mine = said.group(1) == "i"
            text = text[said.end():]
        text = text.strip(' "\u201c\u201d')
        if re.search(r"\w", text):
            chat.append((mine, text, start))
        # the last line, or a safety limit if these lyrics are worded differently
        if re.search(r"\b(be friends|wait and see)\b", low) or len(chat) >= 14:
            if k < i:
                chat, mine = [], False
    return chat or None


def paint_chat(frame, chat, pos):
    w, h = frame.size
    wide = int(min(w * 0.56, h * 0.68))
    left, top, bottom = (w - wide) // 2, int(h * 0.11), int(h * 0.94)
    px = max(10, int(h * 0.032))
    pad, line_h = int(px * 0.7), int(px * 1.3)
    blue, grey = (10, 132, 255), (229, 229, 234)
    panel = Image.new("RGB", (wide, bottom - top), (255, 255, 255))
    d = ImageDraw.Draw(panel)
    font = load_font("segoeui.ttf", px, " ".join(text for _, text, _ in chat))
    small = load_font("segoeui.ttf", max(8, int(px * 0.65)))

    y = panel.height - int(px * 3.2)  # newest at the bottom, older ones move up
    newest = True
    for mine, text, when in reversed(chat):
        rows = [""]
        for word in text.split():
            trial = (rows[-1] + " " + word).strip()
            if rows[-1] and font.getlength(trial) > wide * 0.68:
                rows.append(word)
            else:
                rows[-1] = trial
        bw = int(max(font.getlength(r) for r in rows)) + pad * 2
        bh = line_h * len(rows) + pad
        bubble = Image.new("RGBA", (bw, bh))
        b = ImageDraw.Draw(bubble)
        b.rounded_rectangle((0, 0, bw - 1, bh - 1), radius=(line_h + pad) // 2,
                            fill=blue if mine else grey)
        for n, row in enumerate(rows):
            write(b, (pad, pad // 2 + n * line_h), row, font,
                  (255, 255, 255) if mine else (0, 0, 0))
        if newest:
            if mine:
                write(d, (wide - pad - small.getlength("Delivered"), y + 3),
                      "Delivered", small, (140, 140, 145))
            p = min(1.0, max(0.05, (pos - when) / 0.22))  # pop in
            grow = 1 + 2.7 * (p - 1) ** 3 + 1.7 * (p - 1) ** 2
            small_one = bubble.resize((max(1, int(bw * grow)), max(1, int(bh * grow))))
            x = wide - pad - small_one.width if mine else pad
            panel.paste(small_one, (x, y - small_one.height), small_one)
            newest = False
        else:
            panel.paste(bubble, (wide - pad - bw if mine else pad, y - bh), bubble)
        y -= bh + pad // 2
        if y < 0:
            break

    head = int(px * 3.6)  # contact header
    d.rectangle((0, 0, wide, head), fill=(246, 246, 248))
    d.line((0, head, wide, head), fill=(210, 210, 215), width=1)
    r = int(px * 1.05)
    d.ellipse((wide // 2 - r, px // 3, wide // 2 + r, px // 3 + r * 2), fill=(150, 154, 166))
    d.text((wide // 2, px // 3 + r), "H", font=font, anchor="mm", fill=(255, 255, 255))
    d.text((wide // 2, head - px * 0.6), "her", font=small, anchor="mm", fill=(0, 0, 0))
    d.line((pad + px // 2, head // 2 - px // 2, pad, head // 2,
            pad + px // 2, head // 2 + px // 2), fill=blue, width=max(2, px // 7))

    low = panel.height - int(px * 2)  # the typing bar
    d.rounded_rectangle((pad, low, wide - pad, low + int(px * 1.6)), radius=int(px * 0.8),
                        outline=(200, 200, 205), width=1)
    d.text((pad * 2, low + px * 0.8), "iMessage", font=small, anchor="lm", fill=(160, 160, 165))

    mask = Image.new("L", panel.size)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, wide - 1, panel.height - 1),
                                           radius=int(px * 1.5), fill=255)
    frame.paste(panel, (left, top), mask)


def restart():
    """Start a fresh copy, which reads the new live wallpaper setting."""
    if instance.get("lock"):  # or the new copy would think one is still running
        ctypes.windll.kernel32.CloseHandle(ctypes.c_void_p(instance.pop("lock")))
    args = [a for a in sys.argv[1:] if a not in ("--window", "--child")]  # menu wins now
    program = sys.executable
    quiet = os.path.join(os.path.dirname(program), "pythonw.exe")
    if "--console" not in args and os.path.exists(quiet):
        program, args = quiet, args + ["--child"]
    _log(f"Restarting with {os.path.basename(program)} {args}")
    subprocess.Popen([program, os.path.abspath(__file__)] + args, cwd=HERE)


def restore_wallpaper():
    path = ctypes.create_unicode_buffer(260)
    ctypes.windll.user32.SystemParametersInfoW(0x73, 260, path, 0)
    ctypes.windll.user32.SystemParametersInfoW(0x14, 0, path, 0)


def minimize_console():
    get_console = ctypes.windll.kernel32.GetConsoleWindow
    get_owner = ctypes.windll.user32.GetAncestor
    get_console.restype = get_owner.restype = ctypes.c_void_p
    get_owner.argtypes = [ctypes.c_void_p, ctypes.c_uint]
    console = get_console()
    if console:  # in Windows Terminal the window to minimize is the console's owner
        window = get_owner(console, 3) or console  # 3: root owner
        ctypes.windll.user32.ShowWindow(ctypes.c_void_p(window), 6)  # 6: minimize


CLIENTS = {"1": "youtube", "2": "soundcloud", "3": "itunes", "4": "spotify"}
MENU = """what client are you using
1 youtube
2 soundcloud
3 itunes (not working)
4 spotify
"""


def chosen_client():
    """The answer to the question, carried along as --source=name."""
    return next((a[9:] for a in sys.argv if a.startswith("--source=")), None)


def ask_client():
    print(MENU)
    while True:
        try:
            answer = input("enter submission here: ").strip()
        except (EOFError, KeyboardInterrupt):
            sys.exit()
        if answer in CLIENTS:
            return CLIENTS[answer]
        print("Type 1, 2, 3 or 4.")


awake = {"on": False}


def keep_awake(playing):
    """While music plays, stop Windows from turning the screen off or sleeping."""
    if bool(playing) == awake["on"]:
        return
    awake["on"] = bool(playing)
    # 0x80000000: until changed, 0x1: keep the PC awake, 0x2: keep the screen on
    ctypes.windll.kernel32.SetThreadExecutionState(0x80000000 | (0x3 if playing else 0))


def main():
    _log(f"--- {VERSION} starting: {os.path.basename(sys.executable)} {sys.argv[1:]}")
    quiet = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
    # "--child" marks the second copy. It can't be told apart by sys.stdout, as a
    # copy started from a command window may still have one and start over forever.
    child = "--child" in sys.argv
    if not child and not chosen_client():
        if sys.stdin is None:  # double-clicked: open a command window to ask in
            python = os.path.join(os.path.dirname(sys.executable), "python.exe")
            if os.path.exists(python):
                subprocess.Popen([python, os.path.abspath(__file__)] + sys.argv[1:],
                                 creationflags=0x10)  # 0x10: new console
                return
        else:
            sys.argv.append("--source=" + ask_client())
            if not {"--window", "--console"} & set(sys.argv):
                minimize_console()
    if (not child and sys.stdout is not None and os.path.exists(quiet)
            and not {"--window", "--console"} & set(sys.argv)):
        subprocess.Popen([quiet, os.path.abspath(__file__)] + sys.argv[1:] + ["--child"])  # no cmd box
        return
    if child or sys.stdout is None:  # keep messages in a log file
        if already_running():
            _log("Closed: another copy of TK Player is already running.")
            ctypes.windll.user32.MessageBoxW(
                None, "TK Player is already running. End pythonw.exe in Task Manager, "
                "then open it again.", "TK Player", 0x40)
            return
        sys.stdout = sys.stderr = open(os.path.join(HERE, "tkplayer.log"),
                                       "w", encoding="utf-8", buffering=1)
    ctypes.windll.user32.SetProcessDPIAware()
    ctypes.windll.winmm.timeBeginPeriod(1)  # otherwise waits land on 15.6 ms steps
    settings_file = os.path.join(HERE, "settings.json")
    saved = read_json(settings_file)
    windowed = "--window" in sys.argv or not saved.get("live", True)
    _log(f"--- {VERSION}: live wallpaper {'OFF' if windowed else 'ON'}, "
         f"started with {os.path.basename(sys.executable)} {sys.argv[1:]}")
    root = tk.Tk()
    root.report_callback_exception = lambda *error: _log(
        "Error: " + "".join(traceback.format_exception(*error)))
    w, h = (960, 540) if windowed else (root.winfo_screenwidth(), root.winfo_screenheight())
    root.geometry(f"{w}x{h}+0+0")
    if not windowed:
        root.overrideredirect(True)
    canvas = tk.Canvas(root, width=w, height=h, highlightthickness=0, bg="black")
    canvas.pack(fill="both", expand=True)
    bg = canvas.create_image(0, 0, anchor="nw")
    title = canvas.create_text(0, 0, fill="#ffd6e0")
    shown = {"key": None, "words": []}

    def toggle_full(_=None):
        root.attributes("-fullscreen", not root.attributes("-fullscreen"))

    opening = {"track": None, "at": 0.0}

    if windowed:  # F11 for full screen, Esc to leave
        root.bind("<F11>", toggle_full)
        root.bind("<Escape>", lambda _: root.attributes("-fullscreen", False))

    def face(px):
        return ("Segoe UI", -max(1, int(px)), "bold")

    offsets_file = os.path.join(HERE, "offsets.json")
    offsets = read_json(offsets_file)
    mode_on = {"reggae": False, "fast": bool(read_json(settings_file).get("fast")),
               "locked": bool(read_json(settings_file).get("locked")),
               "theme": read_json(settings_file).get("theme", "off"),
               "words": bool(saved.get("words")), "tv": bool(saved.get("tv")), "live": not windowed}
    keep = {"live": bool(saved.get("live", True))}  # --window alone doesn't change this
    def save_settings():
        write_json(settings_file, {"fast": mode_on["fast"], "locked": mode_on["locked"],
                                   "theme": mode_on["theme"], "words": mode_on["words"], "tv": mode_on["tv"],
                                   "live": keep["live"]})
    def clicked(x, y):
        height = canvas.winfo_height() if windowed else h
        width = canvas.winfo_width() if windowed else w
        for name, (x0, y0, x1, y1) in control_boxes(width, height).items():
            in_menu = name == "lock" or name in MENU_SWITCHES or name.startswith("theme_")
            hidden = not mode_on.get("bar") or (in_menu and not mode_on.get("menu"))
            if not hidden and x0 <= x <= x1 and y0 <= y <= y1:
                if name == "gear":
                    mode_on["menu"] = not mode_on.get("menu")
                elif name == "lock":  # keep the bar on screen, remembered next time
                    mode_on["locked"] = not mode_on["locked"]
                    save_settings()
                elif name == "tv":
                    mode_on["tv"] = not mode_on["tv"]
                    save_settings()
                elif name == "words":
                    mode_on["words"] = not mode_on["words"]
                    save_settings()
                elif name == "live":  # behind the icons <-> normal window
                    keep["live"] = not mode_on["live"]
                    save_settings()
                    mode_on["restart"] = True
                elif name.startswith("theme_"):
                    mode_on["theme"] = name[6:]
                    save_settings()
                elif name == "reggae":
                    mode_on["reggae"] = not mode_on["reggae"]
                elif name == "fast":  # performance mode, remembered next time
                    mode_on["fast"] = not mode_on["fast"]
                    save_settings()
                elif name == "search":
                    mode_on["search"] = True
                elif name == "scrub":
                    if state.get("duration"):
                        mode_on["drag"] = (state.get("track"), scrub_fraction(x, width, height))
                elif name in ("sooner", "later"):  # saved for this song
                    song = " | ".join(state.get("track") or ())
                    offsets[song] = round(offsets.get(song, 0) + (0.25 if name == "sooner" else -0.25), 2)
                    write_json(offsets_file, offsets)
                    print("Lyric offset:", offsets[song], "seconds")
                elif name == "play":
                    send_media("try_toggle_play_pause_async")
                else:
                    send_media("try_skip_next_async" if name == "skip"
                               else "try_skip_previous_async")

    def dragged(x, y):
        drag = mode_on.get("drag")
        if drag:
            width = canvas.winfo_width() if windowed else w
            height = canvas.winfo_height() if windowed else h
            mode_on["drag"] = (drag[0], scrub_fraction(x, width, height))

    def released():
        drag = mode_on.pop("drag", None)
        if drag and drag[0] == state.get("track"):  # not if the song changed
            seek_song(drag[1] * state.get("duration", 0))

    tempo = {"bpm": None, "next": 0.0, "track": None}

    closing = threading.Event()
    root.protocol("WM_DELETE_WINDOW", root.quit)  # Alt+F4 in window mode

    box = {"window": None}

    def open_search():
        if box["window"] and box["window"].winfo_exists():
            box["window"].lift()
            box["entry"].focus_force()
            return
        win = tk.Toplevel(root)
        win.title("tkplayer " + VERSION + " search")
        dark, light = "#1e1e26", "#ffffff"
        x = (root.winfo_screenwidth() - 520) // 2
        win.geometry(f"520x340+{x}+{max(0, int(h * 0.86) - 370)}")
        win.configure(bg=dark)
        win.attributes("-topmost", True)
        entry = tk.Entry(win, font=("Segoe UI", 14), bg="#2e2e3a", fg=light,
                         insertbackground=light, relief="flat")
        entry.pack(fill="x", padx=10, pady=(10, 6), ipady=6)
        status = tk.Label(win, text="Type a song or artist", bg=dark, fg="#a0a0b0",
                          font=("Segoe UI", 10), anchor="w")
        status.pack(fill="x", padx=10)
        results = tk.Listbox(win, font=("Segoe UI", 12), bg=dark, fg=light, relief="flat",
                             highlightthickness=0, activestyle="none",
                             selectbackground="#1e55c3", selectforeground=light)
        results.pack(fill="both", expand=True, padx=10, pady=(4, 10))
        found, answers = [], []
        latest = {"words": "", "timer": None}

        def background(kind, value, work):
            def run():
                try:
                    answers.append((kind, value, work()))
                except Exception as e:
                    print("Search failed:", e)
                    answers.append(("error", value, "Search failed. Check your connection."))
            threading.Thread(target=run, daemon=True).start()

        def search():
            latest["timer"] = None
            words = entry.get().strip()
            if not words or words == latest["words"]:
                return
            if not spotify.get("token", {}).get("refresh_token"):
                status.config(text="Connect your Spotify account to search.")
                return
            latest["words"] = words
            status.config(text="Searching\u2026")
            background("found", words, lambda: find_songs(words))

        def typed(event):
            if event.keysym in ("Return", "Up", "Down", "Escape"):
                return
            if latest["timer"]:
                win.after_cancel(latest["timer"])
            latest["timer"] = win.after(350, search)  # wait for a pause in typing

        def pick(_=None):
            chosen = results.curselection()
            if entry.get().strip() != latest["words"]:
                search()
            elif chosen:
                uri = found[chosen[0]][1]
                status.config(text="Starting\u2026")
                background("played", uri, lambda: play_song(uri))

        def move(step):
            if found:
                now = results.curselection()
                n = min(len(found) - 1, max(0, (now[0] if now else 0) + step))
                results.selection_clear(0, "end")
                results.selection_set(n)
                results.see(n)

        def poll():  # only this thread may touch the window
            while answers:
                kind, value, result = answers.pop(0)
                if kind == "found" and value == latest["words"]:
                    found[:] = result
                    results.delete(0, "end")
                    for label, _ in found:
                        results.insert("end", label)
                    move(0)
                    status.config(text="Enter or double-click to play" if found else "No songs found")
                elif kind == "played" and not result:
                    win.destroy()
                    return
                elif kind in ("played", "error"):
                    status.config(text=result)
                    latest["words"] = "" if kind == "error" else latest["words"]
            win.after(100, poll)

        entry.bind("<KeyRelease>", typed)
        entry.bind("<Return>", pick)
        entry.bind("<Up>", lambda _: move(-1))
        entry.bind("<Down>", lambda _: move(1))
        results.bind("<Double-Button-1>", pick)
        results.bind("<Return>", pick)
        win.bind("<Escape>", lambda _: win.destroy())
        box.update(window=win, entry=entry)
        entry.focus_force()
        poll()

    def draw_frame():
        """Draw one frame. True means the window is closing."""
        if mode_on.pop("search", False):
            open_search()
        keep_awake(state["playing"])  # must stay on this one thread
        if closing.is_set() or mode_on.get("restart"):
            root.quit()
            return True
        t = time.time()
        if tempo["track"] != state.get("track"):  # new song: listen afresh
            tempo.update(track=state.get("track"), bpm=None, next=t + 6)
            audio["onsets"] = np.zeros(0)
        elif t >= tempo["next"] and state["playing"]:
            tempo["next"] = t + 3
            bpm = estimate_bpm(audio["onsets"], audio["rate"] / 1024)
            if bpm:
                tempo["bpm"] = bpm
        w, h = max(canvas.winfo_width(), 2), max(canvas.winfo_height(), 2)
        full_w, full_h = w, h
        fast = mode_on["fast"]
        # big screens (TVs): draw smaller and let Windows stretch it to full size
        cap = 540 if fast else 720
        if h > cap:
            w, h = max(2, round(w * cap / h)), cap
        direct = (fast or h != full_h) and not shown.get("no_blit")
        lines = state["lines"]
        pos = state["pos"] + (t - state["at"] if state["playing"] else 0)
        pos += 0.2 + min(0.2, shown.get("cost", 0))  # lead, plus the time to draw
        pos += offsets.get(" | ".join(state.get("track") or ()), 0)
        i = sum(1 for start, _ in lines if start <= pos) - 1
        cover = state.get("cover")
        colors = cover_colors(cover) if cover else None
        themes = cover_themes(colors) if colors else THEMES
        block = max(i, 0) // 3  # new look every 3 lines
        poster = themes[(block // 2) % 4] if block % 2 else None  # half psychedelic
        if mode_on["reggae"]:
            poster = None
        if shown.get("font") != (song_font["file"], logo_song["on"]):
            shown["font"] = (song_font["file"], logo_song["on"])
            pop_word.cache_clear()  # words drawn earlier used the old font
        key = (state.get("track"), len(lines), i, w, h, id(cover), tapping["version"], song_font["file"])
        if key != shown["key"]:
            shown["key"] = key
            shown["last"], shown["swapped"] = shown.get("clean"), t
            line = (lines[i][1] if i >= 0 else "") or "\u266a"
            start = lines[i][0] if i >= 0 else pos
            end = lines[i + 1][0] if 0 <= i < len(lines) - 1 else start + 4
            n = max(i, 0)
            style = "ransom" if (n // 4) % 2 == 0 else FONTS[(n // 4) % len(FONTS)]
            # medieval songs: 4 lines medieval, then 4 lines ransom note
            ransom_now = shown["ransom"] = song_font["file"] == GOTHIC and (n // 4) % 2 == 1
            if song_font["file"] == GOTHIC:
                style = "ransom" if ransom_now else "seguibl.ttf"
            # normal songs: every 4th line is ransom or LSD junior, taking turns
            collage = None
            if not song_font["file"]:
                style = "seguibl.ttf" if style == "ransom" else style
                if n % 4 == 0:
                    collage = COLLAGE[(n // 4) % 2]
            speed = speed_of(tempo["bpm"], line, end - start)
            mode, shown["bold"] = STYLES[speed][(n // 2) % len(STYLES[speed])]
            shown["speed"] = speed
            song = " | ".join(state.get("track") or ())
            sync_log(f"{song}: source={state.get('source')} position={pos:.1f} "
                     f"line_time={start:.1f} offset={offsets.get(song, 0)} "
                     f"playing={state['playing']}")
            print("Tempo:", round(tempo["bpm"]) if tempo["bpm"] else "?", "->", speed)
            line = join_phrases(line, (state.get("track") or ("", ""))[1])
            # too quick to read one word at a time: keep the words on screen
            if (end - start) / max(len(split_words(line)), 1) < 0.55:
                if shown["bold"] in ("swap", "tall"):
                    shown["bold"] = "neon"
                if mode == "single":
                    mode = "stack"
            shown["drum"] = shown["fx"] = shown["snort"] = None
            logo_song["on"] = is_logo_line(state.get("track"), "stussy")
            shown["logo"] = logo_song["line"] = is_logo_line(state.get("track"), line)
            title_now = (state.get("track") or ("", ""))[1]
            times = read_json(TAPS_FILE).get(song_name(), {}).get(str(i))
            shown["tapped"] = bool(times)
            shown["timeline"] = word_timeline(lines, read_json(TAPS_FILE).get(song_name()),
                                              0.2 + offsets.get(song_name(), 0))
            flip_line = i >= 0 and is_flip_line(state.get("track"), lines[i][1])
            shown["flip_at"] = None
            if flip_line:
                shown["flip_at"] = flip_time(lines[i][1], lines[i][0],
                                             lines[i + 1][0] if i < len(lines) - 1 else lines[i][0] + 4,
                                             times, 0.2 + offsets.get(song_name(), 0))
            shown["chat"] = chat_messages(state.get("track"), lines, i)
            if shown["chat"]:
                shown["words"], shown["bold"] = [], None
            elif times:
                shift = 0.2 + offsets.get(song_name(), 0)  # cancels the lead added to pos
                shown["words"], shown["bold"] = tapped_words(
                    lines[i][1], times, shift, w, h), None
            elif is_white_line(title_now, line):
                shown["words"], shown["bold"] = [], None
                shown["snort"] = snort_words(line, start, end, w, h)
            elif shown["logo"]:  # stacked words, the picture among them
                shown["words"], shown["bold"] = layout(line, start, end, w, h, poster,
                                                       mixed=True), None
            elif collage:
                shown["words"], shown["bold"] = layout(line, start, end, w, h, poster,
                                                       cut=collage), None
                shown["ransom"] = True  # keep other styles off this line
            elif ransom_now:
                shown["words"], shown["bold"] = layout(line, start, end, w, h, poster, style), None
            elif n % 2:  # every other line: the clean animation
                shown["words"], shown["bold"] = [], None
                shown["fx"] = (STYLES_3D[(n // 2) % len(STYLES_3D)],
                               clean_words(line, start, end, w, h,
                                           ACCENTS[(n // 2) % len(ACCENTS)]))
            elif mode == "drum":
                shown["words"] = []
                shown["drum"] = drum_words(line, start, end, w, h, DRUM_COLORS[n % 4])
            elif shown["bold"]:
                shown["words"] = bold_words(line, start, end, w, h, shown["bold"])
            elif mode == "stack":
                shown["words"] = layout(line, start, end, w, h, poster, style)
            else:
                shown["words"] = kinetic(line, start, end, w, h, mode)
        custom = any(shown.get(k) for k in ("chat", "snort", "tapped"))
        by_word = mode_on["words"] and not shown.get("chat") and not shown.get("snort")
        themed = (not by_word and not custom and not mode_on["reggae"] and not shown.get("logo")  # reggae wins
                  and mode_on["theme"] != "off"
                  and mode_on["theme"] in THEME_NAMES)
        covered = by_word or themed
        woven = (not covered and not custom and not shown.get("ransom") and i >= 0 and i % 9 in WOVEN_LINES)
        if woven:
            poster = None  # white words need the darker background
        page = song_font["file"] != TROPI and not shown.get("logo") and not shown.get("ransom") and not woven and not covered and not shown.get("chat") and not shown.get("tapped") and not mode_on["reggae"] and not shown.get("drum") and not shown.get("fx") and not shown.get("snort") and i >= 0 and i % 9 in (6, 7) and shown.get("speed") != "fast" and bool(lines[i][1])
        bass = float(audio["levels"][:8].mean())
        if covered:
            frame, poster = None, None
        elif page:
            end = lines[i + 1][0] if i < len(lines) - 1 else lines[i][0] + 4
            frame = page_view(lines, i, pos, lines[i][0], end, w, h)
            poster = ((214, 236, 250), (90, 120, 255), (25, 45, 90))
        elif shown.get("chat") and not mode_on["reggae"]:
            poster = None
            frame = blurred_backdrop(cover, w, h, t)
        elif (not woven and (shown.get("drum") or shown.get("fx") or shown.get("snort"))
              and not mode_on["reggae"]):
            poster = None
            frame = blurred_backdrop(cover, w, h, t)
        elif not woven and shown.get("bold") and not mode_on["reggae"]:
            back, accent, text_color, _ = BOLD[shown["bold"]]
            frame = Image.new("RGB", (w, h), back)
            poster = (back, accent, text_color)
        else:
            if mode_on["reggae"]:
                frame = psychedelic(t, block * 0.7, bass).resize((w, h), Image.BILINEAR)
            elif poster:
                frame = Image.new("RGB", (w, h), poster[0])
                d = ImageDraw.Draw(frame)
                d.rectangle((0, 0, w, h * 0.28 + math.sin(t) * h * 0.02), fill=poster[1])
                waves_and_bubbles(frame, poster[1], t, bass)
            else:
                blobs = [(220, 40, 80), (110, 20, 110), (255, 120, 160), (150, 10, 50)]
                base = (35, 5, 30)
                art = state.get("cover")
                if art:  # dimmed cover colors, so white words stand out
                    blobs = [tuple(int(v * min(1, 150 / max(lum(c), 1))) for v in c)
                             for c in cover_colors(art)]
                    base = tuple(v // 4 for v in blobs[0])
                small = Image.new("RGB", (96, 54), base)
                d = ImageDraw.Draw(small)
                for n, color in enumerate(blobs):
                    x = 48 + 40 * math.sin(t * (0.8 + n * 0.23) + n * 2)
                    y = 30 + 22 * math.cos(t * (0.65 + n * 0.19) + n)
                    r = 22 + bass * 10
                    d.ellipse((x - r, y - r, x + r, y + r), fill=color)
                frame = liquid(small.filter(ImageFilter.GaussianBlur(9)), t).resize((w, h), Image.BILINEAR)
            if not poster:  # neon streaks shooting across
                d = ImageDraw.Draw(frame, "RGBA")
                for k, c in enumerate([(230, 90, 255), (120, 255, 140)]):
                    p = (t * 0.22 + k * 0.45) % 1.4
                    x, y = w * (p * 1.3 - 0.2), h * (0.95 - p * 0.65 + k * 0.08)
                    for width, alpha in ((14, 45), (4, 230)):
                        d.line((x - w * 0.28, y + h * 0.24, x, y), fill=c + (alpha,), width=width)
        tv = mode_on["tv"]
        bar_color = poster[1] if poster else max(colors, key=lum) if colors else (255, 190, 215)
        if not covered:
            draw_bars(frame, bar_color, tv, state["playing"], tempo["bpm"])
        if not page and not covered and not woven:
            paint(frame, shown["words"], pos, poster)
            if shown.get("drum"):
                paint_drum(frame, shown["drum"], pos)
            if shown.get("fx"):
                paint_3d(frame, *shown["fx"], pos)
            if shown.get("snort"):
                paint_snort(frame, shown["snort"], pos)
            if shown.get("chat"):
                paint_chat(frame, shown["chat"], pos)
        if woven:
            begins = lines[i - (i % 9 - WOVEN_LINES[0])][0]
            first = sum(1 for start, _, _ in shown["timeline"] if start < begins)
            frame = paint_words("off", cover, shown["timeline"], w, h, pos, t, frame, first)
        if by_word and mode_on["reggae"]:  # words over the kaleidoscope
            back = psychedelic(t, block * 0.7, bass).resize((w, h), Image.BILINEAR)
            frame = paint_words("off", cover, shown["timeline"], w, h, pos, t, back)
        elif by_word:
            frame = paint_words(mode_on["theme"], state.get("cover"), shown["timeline"],
                                w, h, pos, t)
        elif themed:
            frame = paint_theme(mode_on["theme"], state.get("cover"), lines, i, w, h, pos)
        if tv and covered:  # themes and word by word get shorter bars in TV mode
            draw_bars(frame, bar_color, tv, state["playing"], tempo["bpm"], 0.22)
        swap = t - shown.get("swapped", 0)
        between = woven and i % 9 != WOVEN_LINES[0]
        if mode_on["theme"] == "off" and not by_word and not between and not shown.get("chat") and shown.get("last") and swap < 0.25 and shown["last"].size == (w, h):
            p = swap / 0.25  # old line rushes past the camera as the new one lands
            zw, zh = int(w / (1 + p * 1.2)), int(h / (1 + p * 1.2))
            old = shown["last"].crop(((w - zw) // 2, (h - zh) // 2,
                                      (w + zw) // 2, (h + zh) // 2)).resize((w, h))
            frame = Image.blend(frame, old, (1 - p) * 0.6)
        else:
            shown["clean"] = frame.copy()
        cover = state.get("cover")
        if cover:
            side = int(h * 0.2)
            edge = int(h * 0.04)
            box = (edge, h - int(h * 0.065) - side)  # bottom left, above the taskbar
            frame.paste(sized_cover(cover, side), box)
        if cover and opening["track"] != state.get("track"):
            opening.update(track=state.get("track"), at=t)
        if cover and not tv and t - opening["at"] < 3:  # the ripple is heavy
            frame = intro(frame, cover, t - opening["at"])
        if is_upside_down(state.get("track")):
            paint_pals(frame, max(0.0, pos))
        if is_lowrider(state.get("track")):
            paint_lowrider(frame, pos, tempo["bpm"])
        px = root.winfo_pointerx() - (canvas.winfo_rootx() if windowed else 0)
        py = root.winfo_pointery() - (canvas.winfo_rooty() if windowed else 0)
        drag = mode_on.get("drag")
        if drag or over_bar(px, py, full_w, full_h, mode_on.get("menu")):
            mode_on["seen"] = t
        hovered = t - mode_on.get("seen", 0) < 1.0  # lingers for a second
        if not hovered:
            mode_on["menu"] = False
        mode_on["bar"] = hovered or mode_on["locked"]
        if mode_on["bar"]:
            draw_controls(frame, state["playing"], mode_on["reggae"], fast,
                          mode_on.get("menu"), mode_on["locked"], mode_on["theme"],
                          mode_on["words"], mode_on["live"], mode_on["tv"])
            duration = state.get("duration", 0)
            if duration:
                at = drag[1] * duration if drag else (
                    state["pos"] + (time.time() - state["at"] if state["playing"] else 0))
                draw_scrubber(frame, min(duration, max(0.0, at)), duration)
        flip_at = shown.get("flip_at")
        shown["flip"] = flip_at is not None and pos >= flip_at
        color = poster[2] if poster else (255, 214, 224)
        if direct:  # the title goes into the picture, as Windows paints over the canvas
            font = load_font("seguibl.ttf", max(8, int(h * 0.025)), state["title"])
            left = (w - font.getlength(state["title"])) / 2
            write(ImageDraw.Draw(frame), (left, h * 0.055), ("TAPPING  " if tapping["on"] else "") + state["title"], font, color)
            if shown.get("flip"):
                frame = frame.transpose(Image.ROTATE_180)
            if not shown.get("direct"):
                canvas.itemconfig(title, text="")
                shown["direct"] = True
            if not blit(canvas.winfo_id(), frame, full_w, full_h):
                print("Direct drawing isn't working here, using the normal way.")
                shown["no_blit"] = True
        else:
            shown["direct"] = False
            if frame.size != (full_w, full_h):
                frame = frame.resize((full_w, full_h), Image.BILINEAR)
            flip = bool(shown.get("flip"))
            if flip:
                frame = frame.transpose(Image.ROTATE_180)
            photo = shown.get("photo")
            if photo and (photo.width(), photo.height()) == frame.size:
                photo.paste(frame)
            else:
                shown["photo"] = photo = ImageTk.PhotoImage(frame)
                canvas.itemconfig(bg, image=photo)
            canvas.coords(title, full_w / 2, full_h * (0.93 if flip else 0.07))
            canvas.itemconfig(title, angle=180 if flip else 0, text=("TAPPING  " if tapping["on"] else "") + state["title"], font=face(full_h * 0.025),
                              fill="#%02x%02x%02x" % poster[2] if poster else "#ffd6e0")
        shown["cost"] = time.time() - t
        if t - shown.get("kept", 0) > 1:
            shown["kept"] = t
            keep_in_place()
        shown.setdefault("first", t)
        shown["frames"] = shown.get("frames", 0) + 1
        if desktop and t - shown["first"] > 5 and not shown.get("reported"):
            shown["reported"] = True
            _log(f"Still drawing after 5 seconds: {shown['frames']} frames")
            report_desktop()

    def draw():
        wait = 100  # after an error, try again shortly
        try:
            if draw_frame():
                return
            wait = max(1, 16 - int(shown["cost"] * 1000))
        except Exception:
            if time.time() - shown.get("error_at", 0) > 10:  # don't flood the log
                shown["error_at"] = time.time()
                _log("Drawing error: " + traceback.format_exc())
        root.after(wait, draw)

    if chosen_client() in (None, "spotify"):
        start_spotify()
    threading.Thread(target=lambda: asyncio.run(watch()), daemon=True).start()
    root.update()
    threading.Thread(target=keep_listening, daemon=True).start()
    threading.Thread(target=watch_tap_keys, daemon=True).start()
    if not windowed:
        attach_to_desktop(root)
        threading.Thread(target=watch_desktop_clicks,
                         args=(clicked, dragged, released, root.winfo_id()),
                         daemon=True).start()
        threading.Thread(target=watch_keys, args=(closing,), daemon=True).start()
    else:
        canvas.bind("<Button-1>", lambda e: clicked(e.x, e.y))
        canvas.bind("<B1-Motion>", lambda e: dragged(e.x, e.y))
        canvas.bind("<ButtonRelease-1>", lambda e: released())
        held = set()

        def key_down(command):
            if command not in held:  # holding a key only counts once
                held.add(command)
                send_media(command)

        for key, command in zip(("space", "Left", "Right"), PLAYER_KEYS.values()):
            root.bind(f"<KeyPress-{key}>", lambda _, c=command: key_down(c))
            root.bind(f"<KeyRelease-{key}>", lambda _, c=command: held.discard(c))
        root.bind("<FocusOut>", lambda _: held.clear())
        root.focus_force()
    signal.signal(signal.SIGINT, lambda *_: root.quit())
    draw()
    root.mainloop()
    root.destroy()
    if not windowed:
        restore_wallpaper()
    if mode_on.get("restart"):
        restart()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        _log("Crashed: " + traceback.format_exc())
        raise
