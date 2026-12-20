#!/usr/bin/env python3
"""
WindowBoot - Openbox window "boot up" and "shutdown" animation
==============================================================
A new window arrives as a titlebar and nothing else, blinks a few times,
then extends down to its real height. When closed via the X button, the
animation reverses: shrinks back to titlebar, blinks, and closes cleanly.
Pure geometry animation driven by ConfigureWindow requests - no compositor
needed, runs entirely on the CPU.

The launch sequence
-------------------
    reveal titlebar -> blink FLASH_COUNT times -> hold -> extend to full
                                                          height

The close sequence
------------------
    shrink to titlebar -> hold -> blink FLASH_COUNT times -> close window

Openbox stays in charge throughout: every step is a request, and the
application ends up at exactly the size, position and size hints it would
have had if this script were not running. That equivalence is the test.

Owning the moment the window first appears
------------------------------------------
The obvious approach - wait for the window, then squash it - always shows
one frame of the full-size window first: Openbox finishes adopting a
window (decorations, placement, focus) before it gets round to reading our
resize request, which took a measured 10-35ms. You see the full-size
border flick past before the titlebar appears.

So instead the window is parked: EWMH lets a client ask for a desktop
before it is mapped, so _NET_WM_DESKTOP is set to a desktop other than the
current one. Openbox then manages, decorates and places it exactly as it
normally would - full-size placement, so nothing moves - but on a desktop
you are not looking at. That is the gap we want: the window is squashed to
its titlebar while nothing is on screen, and then moved to the desktop it
belongs on, appearing already collapsed. Nothing full-size is ever drawn.

Blinking uses the same trick, parking the window and bringing it back.
Both directions are a single instant map/unmap with the geometry preserved
to the pixel, and Openbox rewrites _NET_WM_DESKTOP itself, so nothing of
ours is left behind. It needs at least two desktops; with only one,
preloading and blinking are skipped.

Three approaches that did not survive contact with Openbox:

* Injecting max_height=1 so Openbox maps the window collapsed works, but
  Xt apps such as xterm read-modify-write their hints: they cache the
  injected maximum and re-assert it on every later resize, leaving the
  window stuck at minimum height for good.
* Collapsing the window pre-map with a plain resize avoids that, but then
  Openbox does its placement on a titlebar-sized window: with two windows
  already open, a new xterm landed at x=746 instead of x=854.
* Mapping it minimised (WM_HINTS.initial_state = IconicState) places it
  correctly and hides it, but rc.xml here has <animateIconify>yes</>, so
  Openbox plays its own shrink-to-taskbar animation on every hide and
  reveal - which both fights this animation and depends on the user's
  config. Openbox also refuses to move a window fully off screen (asked
  for y=-39, got y=-26), so that is not a way to hide one either.

Other things that took a while to get right
-------------------------------------------
* Openbox reparents every client into a frame, so get_geometry() reports
  frame-relative coordinates. Absolute coordinates come from
  TranslateCoordinates - and python-xlib's receiver is the *destination*:
  root.translate_coords(win, 0, 0). The other way round returns the
  negated offset, which is a great way to fling windows off screen.
* Openbox reads the x/y of a ConfigureRequest as the position of the
  *frame*, not of the client (requesting x=400 puts the frame at 400 and
  the client at 401). Sending client coordinates walks a window down and
  right by one border and one titlebar per animation.
* Growing sends width/height only, never x/y: a plain resize leaves the
  frame's top-left pinned, so the titlebar stays exactly where Openbox
  put it and the window extends downward.
* Every app with a minimum size (i.e. every terminal) refuses to go near
  titlebar height, so min_height / height_inc / base_height / aspect are
  relaxed in WM_NORMAL_HINTS for the duration and put back exactly as
  they were. Apps rewrite their hints while being resized, so the
  relaxation is re-applied whenever they do.
* Maximised, fullscreen and shaded windows are left alone: their geometry
  belongs to the WM, which ignores resize requests for them.
* Hints, geometry and visibility are restored on exit and on SIGTERM, so
  killing this script mid-animation cannot leave a window squashed or,
  worse, hidden.

Requires: python-xlib
    pip install --user python-xlib          # or: pacman -S python-xlib
                                            # or: apt install python3-xlib
Run:
    python3 main.py [-v]

Autostart (~/.config/openbox/autostart or ~/.config/lxsession/*/autostart):
    python3 /path/to/main.py &
"""

import argparse
import fcntl
import os
import select
import shutil
import signal
import subprocess
import sys
import time

from Xlib import X, Xatom, display, error
from Xlib.protocol import event as xevent

# ---------------------------- configuration ----------------------------
COLLAPSE_HEIGHT = 1        # client height while "titlebar only" (px)

FLASH_COUNT = 3            # titlebar blinks before it extends (0 = none)
FLASH_ON = 0.09            # visible part of a blink (s)
FLASH_OFF = 0.07           # hidden part of a blink (s)

HOLD_DURATION = 0.15       # sit on the titlebar this long before growing (s)
GROW_DURATION = 0.45       # titlebar -> full height (s)

ANIMATE_WIDTH = False      # also widen out from a sliver first
COLLAPSE_WIDTH = 140       # starting width when ANIMATE_WIDTH (px)
WIDTH_DURATION = 0.25      # sliver -> full width (s)

PRELOAD_HIDDEN = True      # map the window hidden, collapse it, then reveal
REVEAL_TIMEOUT = 0.5       # give up waiting for Openbox's iconify animation
FPS = 60                   # animation steps per second
SETTLE_DELAY = 0.15        # re-assert the final size this long afterwards (s)
SETTLE_TRIES = 3           # how many times, if the app keeps resizing itself
TRACK_TIMEOUT = 20.0       # forget windows created but never mapped (s)

MIN_TARGET_HEIGHT = 48     # don't bother animating windows shorter than this
KEEP_ON_SCREEN = True      # keep the grown window inside _NET_WORKAREA
IGNORE_WM_CLASS = set()    # e.g. {"Polybar", "tint2"}; matched against both
                           # WM_CLASS fields, case-insensitively
ANIMATE_TYPES = ("_NET_WM_WINDOW_TYPE_NORMAL", "_NET_WM_WINDOW_TYPE_DIALOG")

# Apps known to mis-handle being squashed to one pixel (see SQUASH_SHY).
# Anything else that turns out to behave this way is added at runtime; these
# are seeded so that the *first* such window of a session is right too.
SQUASH_SHY_SEED = {"lxterminal", "gnome-terminal", "gnome-terminal-server",
                   "xfce4-terminal", "mate-terminal", "terminator", "tilix",
                   "sakura", "roxterm", "guake"}

CLOSE_ANIM = True          # reverse animation on X button press

CENTER_WINDOWS = True      # open new windows in the middle of the screen

PLAY_SFX = True            # play sound effects on open and close
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
SFX_DIR = os.path.join(SCRIPT_DIR, "SFX")
SFX_OPEN = os.path.join(SFX_DIR, "windowopen.wav")
SFX_CLOSE = os.path.join(SFX_DIR, "winclosesfx.wav")
# -----------------------------------------------------------------------

# WM_NORMAL_HINTS flag bits (X11/Xutil.h). Only the two we act on; the rest
# (PMinSize, PResizeInc, PBaseSize) keep their flags and fields, which is
# what makes the relaxation invisible to the application.
F_MAX_SIZE = 1 << 5
F_ASPECT = 1 << 7

# WM_HINTS StateHint and the ICCCM iconic state.
F_STATE = 1 << 1
STATE_ICONIC = 3

MAX_DIM = 32767            # X11 window dimensions are CARD16 / INT16

SIZE_FIELDS = ("flags", "min_width", "min_height", "max_width", "max_height",
               "width_inc", "height_inc", "base_width", "base_height",
               "win_gravity", "min_aspect", "max_aspect")

SIZE_DEFAULTS = {"flags": 0, "min_width": 0, "min_height": 0, "max_width": 0,
                 "max_height": 0, "width_inc": 0, "height_inc": 0,
                 "base_width": 0, "base_height": 0,
                 "win_gravity": X.NorthWestGravity}

HINT_FIELDS = ("flags", "input", "initial_state", "icon_pixmap", "icon_window",
               "icon_x", "icon_y", "icon_mask", "window_group")

VERBOSE = False


def log(fmt, *a):
    if VERBOSE:
        sys.stderr.write("windowboot: " + (fmt % a if a else fmt) + "\n")
        sys.stderr.flush()


def ease_out(p):
    """Cubic ease-out: quick off the titlebar, gentle into full size."""
    return 1.0 - (1.0 - p) ** 3


def lerp(a, b, p):
    return int(round(a + (b - a) * p))


# ------------------------------- X11 setup -----------------------------

d = display.Display()
screen = d.screen()
root = screen.root

NET_WM_WINDOW_TYPE = d.intern_atom("_NET_WM_WINDOW_TYPE")
NET_WM_STATE = d.intern_atom("_NET_WM_STATE")
NET_WM_STATE_FULLSCREEN = d.intern_atom("_NET_WM_STATE_FULLSCREEN")
NET_WM_STATE_MAX_VERT = d.intern_atom("_NET_WM_STATE_MAXIMIZED_VERT")
NET_WM_STATE_SHADED = d.intern_atom("_NET_WM_STATE_SHADED")
NET_CLIENT_LIST = d.intern_atom("_NET_CLIENT_LIST")
NET_FRAME_EXTENTS = d.intern_atom("_NET_FRAME_EXTENTS")
NET_WORKAREA = d.intern_atom("_NET_WORKAREA")
NET_CURRENT_DESKTOP = d.intern_atom("_NET_CURRENT_DESKTOP")
NET_WM_DESKTOP = d.intern_atom("_NET_WM_DESKTOP")
NET_NUMBER_OF_DESKTOPS = d.intern_atom("_NET_NUMBER_OF_DESKTOPS")
NET_ACTIVE_WINDOW = d.intern_atom("_NET_ACTIVE_WINDOW")
NET_CLOSE_WINDOW = d.intern_atom("_NET_CLOSE_WINDOW")
WM_STATE = d.intern_atom("WM_STATE")
ANIMATE_TYPE_ATOMS = {d.intern_atom(n) for n in ANIMATE_TYPES}

# Requests aimed at windows owned by other clients race against those
# clients exiting, so BadWindow/BadDrawable/BadMatch turn up asynchronously
# and would otherwise be raised out of some unrelated call much later.
# Replies we actually wait for still raise, and are handled at the call site.
d.set_error_handler(lambda err, req: log("ignored async %s",
                                         err.__class__.__name__))


def prop(win, atom):
    """Full property value as a list, or None."""
    try:
        p = win.get_full_property(atom, X.AnyPropertyType)
    except error.XError:
        return None
    return list(p.value) if p else None


def workarea():
    """Work area of the current desktop (x, y, w, h), panels excluded."""
    wa = prop(root, NET_WORKAREA)
    if wa and len(wa) >= 4:
        desk = prop(root, NET_CURRENT_DESKTOP) or [0]
        i = desk[0] * 4
        if i + 4 > len(wa):
            i = 0
        return tuple(wa[i:i + 4])
    return (0, 0, screen.width_in_pixels, screen.height_in_pixels)


def client_list():
    return prop(root, NET_CLIENT_LIST) or []


_lock_file = None


def is_openbox_or_lxde():
    """Check if running in Openbox or LXDE."""
    session = (os.environ.get("DESKTOP_SESSION") or "").lower()
    xdg_desktop = (os.environ.get("XDG_CURRENT_DESKTOP") or "").lower()
    if any(k in session for k in ("openbox", "lxde")) or any(k in xdg_desktop for k in ("openbox", "lxde")):
        return True

    net_check = d.intern_atom("_NET_SUPPORTING_WM_CHECK")
    net_name = d.intern_atom("_NET_WM_NAME")
    for _ in range(5):
        try:
            p = root.get_full_property(net_check, X.AnyPropertyType)
            if p and p.value:
                wm_win = d.create_resource_object("window", p.value[0])
                name_prop = wm_win.get_full_property(net_name, X.AnyPropertyType)
                if name_prop and name_prop.value:
                    val = name_prop.value
                    if isinstance(val, bytes):
                        val = val.decode("utf-8", errors="ignore")
                    if "openbox" in val.lower():
                        return True
        except Exception:
            pass
        time.sleep(0.1)

    return False


def acquire_single_instance_lock():
    """Ensure only one instance runs per display."""
    global _lock_file
    runtime_dir = os.environ.get("XDG_RUNTIME_DIR", "/tmp")
    disp = os.environ.get("DISPLAY", ":0").replace(":", "_").replace("/", "_")
    lock_path = os.path.join(runtime_dir, f"openbox-animations-{disp}.lock")
    try:
        _lock_file = open(lock_path, "w")
        fcntl.flock(_lock_file.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        _lock_file.write(str(os.getpid()) + "\n")
        _lock_file.flush()
        return True
    except (IOError, OSError):
        return False


def wm_state(win):
    """ICCCM WM_STATE value, or None. Note that Openbox only writes this
    once a window is actually shown, so a parked window has none."""
    st = prop(win, WM_STATE)
    return st[0] if st else None


STICKY = 0xFFFFFFFF          # _NET_WM_DESKTOP "on all desktops"


def desktops():
    n = prop(root, NET_NUMBER_OF_DESKTOPS)
    return n[0] if n else 1


def current_desktop():
    c = prop(root, NET_CURRENT_DESKTOP)
    return c[0] if c else 0


def window_desktop(win):
    v = prop(win, NET_WM_DESKTOP)
    return v[0] if v else None


def park_desktop(home):
    """A desktop that is not `home`, or None if there is nowhere to park."""
    n = desktops()
    if n < 2 or home is None or home == STICKY:
        return None
    return (home + 1) % n


def send_to_desktop(win, desk):
    """Move a managed window between desktops. Instant, and Openbox keeps
    the geometry to the pixel - unlike iconify, which it may animate."""
    try:
        root.send_event(
            xevent.ClientMessage(window=win, client_type=NET_WM_DESKTOP,
                                 data=(32, [desk, 1, 0, 0, 0])),
            event_mask=X.SubstructureRedirectMask | X.SubstructureNotifyMask)
        d.flush()
        return True
    except error.XError:
        return False


def activate(win):
    """Ask for focus, as a newly mapped window would normally get. Parking
    a window costs it the focus, so this puts it back."""
    try:
        root.send_event(
            xevent.ClientMessage(window=win, client_type=NET_ACTIVE_WINDOW,
                                 data=(32, [1, X.CurrentTime, 0, 0, 0])),
            event_mask=X.SubstructureRedirectMask | X.SubstructureNotifyMask)
        d.flush()
    except error.XError:
        pass


def close_window(win):
    """Ask Openbox/EWMH to close a window."""
    try:
        root.send_event(
            xevent.ClientMessage(window=win, client_type=NET_CLOSE_WINDOW,
                                 data=(32, [X.CurrentTime, 2, 0, 0, 0])),
            event_mask=X.SubstructureRedirectMask | X.SubstructureNotifyMask)
        d.flush()
    except error.XError:
        pass


def find_close_button(win):
    """Find the Close button window in the Openbox frame for client window `win`."""
    try:
        parent = win.query_tree().parent
        if not parent or parent.id == root.id:
            return None
        for c in parent.query_tree().children:
            cg = c.get_geometry()
            if cg.y <= 2 and cg.height >= 12 and cg.width >= 50:
                children = c.query_tree().children
                # In Openbox's frame.c, close button is child 7
                if len(children) >= 8:
                    return children[7]
                # Fallback: rightmost button with square dimensions
                close_btn = None
                max_x = -1
                for sc in children:
                    sg = sc.get_geometry()
                    if 8 <= sg.width < 50 and 8 <= sg.height < 50:
                        if sg.x > max_x:
                            max_x = sg.x
                            close_btn = sc
                return close_btn
    except error.XError:
        return None
    return None


def find_audio_player():
    for cmd in ("paplay", "pw-play", "aplay", "canberra-gtk-play"):
        if shutil.which(cmd):
            return cmd
    return None


AUDIO_PLAYER = find_audio_player()


def play_sfx(path):
    if not PLAY_SFX or not AUDIO_PLAYER or not os.path.exists(path):
        return
    try:
        if AUDIO_PLAYER == "canberra-gtk-play":
            subprocess.Popen([AUDIO_PLAYER, "-f", path],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        else:
            subprocess.Popen([AUDIO_PLAYER, path],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except Exception:
        pass


# --------------------------- WM_NORMAL_HINTS ---------------------------

def read_size_hints(win):
    """WM_NORMAL_HINTS as a plain dict, or None if the window has none.
    Missing numeric fields are defaulted so callers can index freely; the
    aspect sub-structs are only carried over if they were there."""
    try:
        h = win.get_wm_normal_hints()
    except error.XError:
        return None
    if h is None:
        return None
    hints = dict(SIZE_DEFAULTS)
    for k in SIZE_FIELDS:
        if k in h._data:
            hints[k] = h._data[k]
    return hints


def write_size_hints(win, hints):
    if hints is None:
        return False
    try:
        win.set_wm_normal_hints(**hints)
        d.flush()
        return True
    except error.XError:
        return False


def relax(hints, keep_min=False):
    """Copy of `hints` with everything that could stop the window being one
    pixel tall taken out. Only fields the application itself owns are
    touched, so an app that rewrites its hints later simply puts its own
    correct values back - nothing of ours can outlive the animation.

    With keep_min the declared minimum height is left in place; only the
    increment and aspect grid is opened up. See SQUASH_SHY.
    """
    h = dict(hints)
    h["flags"] = hints["flags"] & ~F_ASPECT
    if not keep_min:
        h["min_height"] = 1
    h["height_inc"] = 1
    h["base_height"] = 0
    if h["flags"] & F_MAX_SIZE and not h["max_height"]:
        h["max_height"] = MAX_DIM   # PMaxSize with max_height 0 forbids all
    if ANIMATE_WIDTH:
        h["min_width"] = min(h["min_width"], COLLAPSE_WIDTH)
        h["width_inc"] = 1
        h["base_width"] = 0
        if h["flags"] & F_MAX_SIZE and not h["max_width"]:
            h["max_width"] = MAX_DIM
    return h


def size_sig(hints):
    """Identity of a hints write, used to recognise our own echo."""
    if hints is None:
        return None
    return tuple(hints.get(k) for k in
                 ("flags", "min_width", "min_height", "max_width",
                  "max_height", "width_inc", "height_inc",
                  "base_width", "base_height"))


# ------------------------------- WM_HINTS ------------------------------

def read_wm_hints(win):
    try:
        h = win.get_wm_hints()
    except error.XError:
        return None
    if h is None:
        return None
    return {k: h._data[k] for k in HINT_FIELDS if k in h._data}


def write_wm_hints(win, hints):
    if hints is None:
        return False
    try:
        win.set_wm_hints(**hints)
        d.flush()
        return True
    except error.XError:
        return False


def wants_iconic(hints):
    """Did the application itself ask to start minimised?"""
    return bool(hints and hints.get("flags", 0) & F_STATE
                and hints.get("initial_state") == STATE_ICONIC)


# --------------------------- collapse strategy -------------------------

# Some toolkits recompute their whole layout from whatever size they happen
# to have. Squash one of those to a single pixel and it derives nonsense
# from the degenerate geometry - VTE terminals end up with a negative
# base_height and then ask for a window half again as tall as the one they
# opened with. Nothing in the hints says which apps do this, so it is
# learned instead: any app that will not come to rest at the size it asked
# for gets remembered here, and its later windows are only collapsed as far
# as their own declared minimum, which keeps their arithmetic in range.
SQUASH_SHY = {c.lower() for c in SQUASH_SHY_SEED}


def class_key(win):
    try:
        cls = win.get_wm_class()
    except error.XError:
        return None
    if not cls:
        return None
    return ((cls[1] or cls[0] or "") if len(cls) > 1 else cls[0]).lower() or None


def collapse_plan(win, hints, target_h):
    """(collapsed height, hints to animate under, app class) for a window."""
    key = class_key(win)
    if key and key in SQUASH_SHY:
        floor = hints["min_height"] or max(COLLAPSE_HEIGHT, target_h // 5)
        floor = max(COLLAPSE_HEIGHT, min(floor, target_h))
        return floor, relax(hints, keep_min=True), key
    return min(COLLAPSE_HEIGHT, target_h), relax(hints), key


# ---------------------------- window filtering -------------------------

def skip_reason(win):
    """Why this window should not be animated, or None if it should be.
    Safe to call before the window is mapped: properties that are not set
    yet simply don't disqualify it, and it is re-checked as they appear."""
    try:
        if win.get_attributes().override_redirect:
            return "override-redirect"
    except error.XError:
        return "gone"

    types = prop(win, NET_WM_WINDOW_TYPE)
    if types and not (set(types) & ANIMATE_TYPE_ATOMS):
        return "window type"

    state = prop(win, NET_WM_STATE)
    if state:
        # These states hand geometry control to the WM: it ignores resize
        # requests for such windows, which would leave them collapsed.
        if NET_WM_STATE_FULLSCREEN in state:
            return "fullscreen"
        if NET_WM_STATE_MAX_VERT in state:
            return "maximised"
        if NET_WM_STATE_SHADED in state:
            return "shaded"

    if IGNORE_WM_CLASS:
        try:
            cls = win.get_wm_class()
        except error.XError:
            cls = None
        if cls:
            wanted = {c.lower() for c in IGNORE_WM_CLASS}
            if {c.lower() for c in cls if c} & wanted:
                return "ignored WM_CLASS"
    return None


# ------------------------------- geometry ------------------------------

def frame_extents(win):
    """(left, right, top, bottom) decoration thickness in px."""
    ext = prop(win, NET_FRAME_EXTENTS)
    if ext and len(ext) >= 4:
        return tuple(ext[:4])
    # No _NET_FRAME_EXTENTS: derive it from the frame, or assume undecorated.
    try:
        parent = win.query_tree().parent
        if parent is None or parent.id == root.id:
            return (0, 0, 0, 0)
        cg = win.get_geometry()
        fg = parent.get_geometry()
        return (cg.x, max(0, fg.width - cg.x - cg.width),
                cg.y, max(0, fg.height - cg.y - cg.height))
    except error.XError:
        return (0, 0, 0, 0)


def target_position(win, target_w, target_h):
    """Where the frame should sit once the window has grown, in root coordinates."""
    left, right, top, bottom = frame_extents(win)
    wx, wy, ww, wh = workarea()
    if CENTER_WINDOWS:
        fx = wx + max(0, (ww - (left + target_w + right)) // 2)
        fy = wy + max(0, (wh - (top + target_h + bottom)) // 2)
        return (fx, fy)
    try:
        pos = root.translate_coords(win, 0, 0)
    except error.XError:
        return None
    fx, fy = pos.x - left, pos.y - top
    if KEEP_ON_SCREEN:
        fy = max(wy, min(fy, wy + wh - (top + target_h + bottom)))
        fx = max(wx, min(fx, wx + ww - (left + target_w + right)))
    return (fx, fy)


# ------------------------------ animation ------------------------------

class Anim:
    """One window revealing, blinking and then growing out of its titlebar."""

    def __init__(self, win, target_w, target_h, x, y, hints, now,
                 collapse_h=None, key=None, shown=True, home=None):
        self.win = win
        self.wid = win.id
        self.target_w = target_w       # client size to end up at
        self.target_h = target_h
        self.x = x                     # frame position (see target_position)
        self.y = y
        self.hints = hints          # the app's own hints, restored at the end
        self.collapse_h = COLLAPSE_HEIGHT if collapse_h is None else collapse_h
        self.key = key              # WM_CLASS, for the SQUASH_SHY list
        self.our_sig = None         # signature of the relaxed copy we wrote
        self.start_w = min(COLLAPSE_WIDTH, target_w) if ANIMATE_WIDTH else target_w

        # Timeline. The blinking ends on a visible beat, then the titlebar
        # is held still for a moment so the extension reads as a separate
        # movement rather than the tail of the last blink.
        period = FLASH_ON + FLASH_OFF
        self.flash_end = max(0.0, FLASH_COUNT * period - FLASH_OFF)
        self.hold_end = self.flash_end + HOLD_DURATION
        self.width_end = self.hold_end + (WIDTH_DURATION if ANIMATE_WIDTH else 0.0)
        self.total = self.width_end + GROW_DURATION

        self.t0 = now
        self.sent = None
        self.shown = shown          # False for a window still parked
        self.hidden_by_us = not shown
        self.home = home            # desktop the window belongs on
        self.park = park_desktop(home)   # None if we cannot park it
        # A window that starts hidden is minimised, and Openbox may animate
        # the restore (rc.xml <animateIconify>). So it is deiconified while
        # parked on another desktop, where that animation cannot be seen,
        # and only brought over once the frame has settled at the collapsed
        # size. reveal() does that; until then the timeline has not started.
        self.pending = not shown
        self.pending_until = now + REVEAL_TIMEOUT
        self.parked_for_reveal = False
        self.settle_at = None
        self.settle_left = SETTLE_TRIES
        # Our own resizes come back as ConfigureNotify, which wakes the event
        # loop; without an explicit next-frame time the animation would step
        # as fast as the loop can spin and flood Openbox with requests.
        self.next_frame = now

    # -- timeline ------------------------------------------------------
    def x0(self):
        """Sliver start x, centred on where the finished window will be."""
        return self.x + (self.target_w - self.start_w) // 2

    def visible_at(self, t):
        if self.park is None or t >= self.flash_end:
            return True         # nowhere to park it, so no blinking
        return (t % (FLASH_ON + FLASH_OFF)) < FLASH_ON

    def rect(self, now):
        """Client rect for this instant, or None once the growth is done."""
        t = now - self.t0
        if t >= self.total:
            return None
        if t < self.hold_end:
            return (self.x0(), self.start_w, self.collapse_h)
        if t < self.width_end:
            p = ease_out((t - self.hold_end) / WIDTH_DURATION)
            w = lerp(self.start_w, self.target_w, p)
            x = self.x if w >= self.target_w else lerp(self.x0(), self.x, p)
            return (x, w, self.collapse_h)
        p = ease_out((t - self.width_end) / GROW_DURATION)
        return (self.x, self.target_w,
                max(self.collapse_h, lerp(self.collapse_h, self.target_h, p)))

    def send(self, x, w, h):
        """Ask Openbox for this geometry: client width/height. Positions the
        window on initial placement (or center), then resizes in place without
        altering y so the titlebar stays pinned."""
        keys = {"width": w, "height": h}
        if self.sent is None:
            keys["x"] = x
            keys["y"] = self.y
        elif ANIMATE_WIDTH and self.sent[0] != x:
            keys["x"] = x
        try:
            self.win.configure(**keys)
            d.flush()
        except error.XError:
            return False
        self.sent = (x, w, h)
        return True

    def show(self):
        """Bring the window to the desktop it belongs on, and take the focus
        back - parking it will have handed the focus to something else."""
        if self.home is None or not send_to_desktop(self.win, self.home):
            return False
        self.shown = True
        self.hidden_by_us = False
        activate(self.win)
        return True

    def hide(self):
        """Park it on another desktop: instant, and the geometry survives."""
        if self.park is None or not send_to_desktop(self.win, self.park):
            return False
        self.shown = False
        self.hidden_by_us = True
        return True

    def set_visible(self, want):
        if want == self.shown:
            return True
        return self.show() if want else self.hide()

    def reveal(self, now):
        """Waiting-room for a minimised window: deiconify it out of sight,
        and bring it over as soon as it is the size we asked for. Returns
        True once the window is on screen and the timeline can start."""
        if self.park is None:               # nowhere to hide the restore
            self.pending = False
            self.show()
            self.t0 = now
            return True
        if self.parked_for_reveal is False:
            send_to_desktop(self.win, self.park)
            try:
                self.win.map()              # deiconify, off screen
                d.flush()
            except error.XError:
                return False
            self.parked_for_reveal = True
            self.shown = False
            self.hidden_by_us = True
            return False
        if now < self.pending_until and not self.frame_settled():
            return False                    # Openbox is still animating it
        self.pending = False
        self.show()
        self.t0 = now                       # the animation starts now
        log("0x%x revealed", self.wid)
        return True

    def frame_settled(self):
        """Is the frame the size we asked for, i.e. has Openbox finished any
        iconify animation of its own?"""
        left, right, top, bottom = frame_extents(self.win)
        try:
            fg = self.win.query_tree().parent.get_geometry()
        except error.XError:
            return True
        return (fg.height == top + self.collapse_h + bottom
                and fg.width == left + self.target_w + right)

    def relax_hints(self):
        """Keep the size constraints out of the way. Apps rewrite their
        hints while being resized, so this gets re-applied on every
        WM_NORMAL_HINTS change until the animation is over."""
        relaxed = relax(self.hints, keep_min=self.collapse_h > COLLAPSE_HEIGHT)
        if write_size_hints(self.win, relaxed):
            self.our_sig = size_sig(relaxed)

    def on_hints_changed(self):
        """The app (or someone else) rewrote WM_NORMAL_HINTS mid-animation."""
        hints = read_size_hints(self.win)
        if hints is None or size_sig(hints) == self.our_sig:
            return                      # our own write echoing back
        self.hints = hints              # remember the app's newest values
        self.relax_hints()
        log("0x%x hints rewritten mid-animation, re-relaxed", self.wid)

    def finish(self):
        """Put the app's hints back and hand it the size it asked for."""
        write_size_hints(self.win, self.hints)
        self.send(self.x, self.target_w, self.target_h)
        self.settle_at = time.monotonic() + SETTLE_DELAY

    def settle(self, now):
        """VTE-based terminals and other toolkits recompute their preferred
        size from the squashed layout and ask for something else entirely
        once we let go, so the final size is re-asserted a few times before
        conceding the window to its app. Returns True when done."""
        try:
            g = self.win.get_geometry()
        except error.XError:
            return True
        if abs(g.height - self.target_h) <= 2 and abs(g.width - self.target_w) <= 2:
            return True
        self.settle_left -= 1
        log("0x%x came to rest at %dx%d, re-asserting %dx%d (%d tries left)",
            self.wid, g.width, g.height, self.target_w, self.target_h,
            self.settle_left)
        self.sent = None                # force the position out again too
        self.send(self.x, self.target_w, self.target_h)
        if self.settle_left <= 0:
            if self.key and self.key not in SQUASH_SHY:
                SQUASH_SHY.add(self.key)
                log("%s does not survive being squashed to %dpx; its next "
                    "windows will only collapse to their minimum height",
                    self.key, self.collapse_h)
            return True
        self.settle_at = now + SETTLE_DELAY
        return False

    def abandon(self):
        """Give the window back to its app: right hints, right size, and
        above all on the desktop where the user can see it - never leave one
        of these parked."""
        write_size_hints(self.win, self.hints)
        self.send(self.x, self.target_w, self.target_h)
        if self.pending:
            try:
                self.win.map()          # may still be minimised
                d.flush()
            except error.XError:
                pass
        if not self.shown:
            self.show()


class CloseAnim:
    """One window shrinking down into its titlebar, blinking, and then closing."""

    def __init__(self, win, start_w, start_h, x, y, hints, now,
                 collapse_h=None, key=None, home=None):
        self.win = win
        self.wid = win.id
        self.start_w = start_w
        self.start_h = start_h
        self.x = x
        self.y = y
        self.hints = hints
        self.collapse_h = COLLAPSE_HEIGHT if collapse_h is None else collapse_h
        self.key = key
        self.our_sig = None
        self.min_w = min(COLLAPSE_WIDTH, start_w) if ANIMATE_WIDTH else start_w

        period = FLASH_ON + FLASH_OFF
        self.shrink_end = GROW_DURATION
        self.width_end = self.shrink_end + (WIDTH_DURATION if ANIMATE_WIDTH else 0.0)
        self.hold_end = self.width_end + HOLD_DURATION
        flash_duration = max(0.0, FLASH_COUNT * period - FLASH_OFF) if FLASH_COUNT > 0 else 0.0
        self.flash_end = self.hold_end + flash_duration
        self.total = self.flash_end

        self.t0 = now
        self.sent = None
        self.shown = True
        self.hidden_by_us = False
        self.home = home if home is not None else window_desktop(win)
        if self.home is None:
            self.home = current_desktop()
        self.park = park_desktop(self.home)
        self.next_frame = now

    def x0(self):
        """Sliver start x, centred on where the finished window was."""
        return self.x + (self.start_w - self.min_w) // 2

    def visible_at(self, t):
        if self.park is None or t < self.hold_end or FLASH_COUNT == 0:
            return True
        t_flash = t - self.hold_end
        if t_flash >= (self.flash_end - self.hold_end):
            return False
        return (t_flash % (FLASH_ON + FLASH_OFF)) < FLASH_ON

    def rect(self, now):
        """Client rect for this instant, or None once the collapse is done."""
        t = now - self.t0
        if t >= self.total:
            return None
        if t < self.shrink_end:
            p = ease_out(t / max(0.001, GROW_DURATION))
            h = max(self.collapse_h, lerp(self.start_h, self.collapse_h, p))
            return (self.x, self.start_w, h)
        if t < self.width_end:
            p = ease_out((t - self.shrink_end) / max(0.001, WIDTH_DURATION))
            w = lerp(self.start_w, self.min_w, p)
            x = lerp(self.x, self.x0(), p)
            return (x, w, self.collapse_h)
        return (self.x0(), self.min_w, self.collapse_h)

    def send(self, x, w, h):
        """Ask Openbox for this geometry. A plain resize without x/y leaves
        the window's top-left (titlebar) exactly where it is on screen, so
        the titlebar stays completely stationary while height collapses."""
        keys = {"width": w, "height": h}
        if ANIMATE_WIDTH and (self.sent is None or self.sent[0] != x):
            keys["x"] = x
        try:
            self.win.configure(**keys)
            d.flush()
        except error.XError:
            return False
        self.sent = (x, w, h)
        return True

    def show(self):
        if self.home is None or not send_to_desktop(self.win, self.home):
            return False
        self.shown = True
        self.hidden_by_us = False
        return True

    def hide(self):
        if self.park is None or not send_to_desktop(self.win, self.park):
            return False
        self.shown = False
        self.hidden_by_us = True
        return True

    def set_visible(self, want):
        if want == self.shown:
            return True
        return self.show() if want else self.hide()

    def relax_hints(self):
        relaxed = relax(self.hints, keep_min=self.collapse_h > COLLAPSE_HEIGHT)
        if write_size_hints(self.win, relaxed):
            self.our_sig = size_sig(relaxed)

    def on_hints_changed(self):
        hints = read_size_hints(self.win)
        if hints is None or size_sig(hints) == self.our_sig:
            return
        self.hints = hints
        self.relax_hints()

    def close(self):
        """Restore the window's original hints and dimensions before closing so
        applications that save window geometry on exit (e.g. PCManFM, GTK apps)
        save their real, full size rather than the collapsed animation size."""
        self.hide()
        write_size_hints(self.win, self.hints)
        self.send(self.x, self.start_w, self.start_h)
        close_window(self.win)

    def abandon(self):
        write_size_hints(self.win, self.hints)
        self.send(self.x, self.start_w, self.start_h)
        if not self.shown:
            self.show()


class Tracked:
    """A toplevel seen at CreateNotify. Nothing has been done to it except,
    if PRELOAD_HIDDEN, asking to be put on another desktop so that we own
    the moment it first appears."""

    def __init__(self, win, w, h, now):
        self.win = win
        self.wid = win.id
        self.w = max(1, w)
        self.h = max(1, h)
        self.skip = None
        self.reparented = False
        self.deadline = now + TRACK_TIMEOUT
        self.home = None           # desktop it should end up on
        self.parked = False
        self.wmh = None            # the app's own WM_HINTS, to be restored
        self.wmh_sig = None        # what we last wrote, to spot the echo
        self.started = False


class Boot:
    def __init__(self):
        self.tracked = {}      # wid -> Tracked (created, not yet animating)
        self.anims = {}        # wid -> Anim    (running)
        self.close_anims = {}  # wid -> CloseAnim (closing)
        self.close_buttons = {}  # btn_wid -> client_wid
        self.wid_to_btn = {}     # client_wid -> btn_wid
        self.handled = set()   # wids already dealt with this client-list
        self.known = set(client_list())
        self.frame_interval = 1.0 / max(1, FPS)
        if CLOSE_ANIM:
            for wid in self.known:
                win = d.create_resource_object("window", wid)
                self.register_close_button(win)

    def register_close_button(self, win):
        if not CLOSE_ANIM:
            return
        wid = win.id
        if wid in self.wid_to_btn:
            return
        btn = find_close_button(win)
        if btn is None:
            return
        for mod in (0, X.LockMask, 1 << 4, (1 << 4) | X.LockMask):
            try:
                btn.grab_button(1, mod, False, X.ButtonPressMask,
                                X.GrabModeAsync, X.GrabModeAsync, X.NONE, X.NONE)
            except error.XError:
                pass
        try:
            d.flush()
            self.close_buttons[btn.id] = wid
            self.wid_to_btn[wid] = btn.id
        except error.XError:
            pass

    def unregister_close_button(self, wid):
        btn_id = self.wid_to_btn.pop(wid, None)
        if btn_id is not None:
            self.close_buttons.pop(btn_id, None)

    def start_close(self, win):
        wid = win.id
        if wid in self.close_anims:
            return
        if wid in self.anims:
            anim = self.anims.pop(wid)
            anim.abandon()
        why = skip_reason(win)
        if why:
            log("0x%x closing directly (%s)", wid, why)
            close_window(win)
            return
        try:
            g = win.get_geometry()
        except error.XError:
            close_window(win)
            return
        if g.height < MIN_TARGET_HEIGHT:
            log("0x%x closing directly (height %dpx)", wid, g.height)
            close_window(win)
            return

        now = time.monotonic()
        left, right, top, bottom = frame_extents(win)
        try:
            pos = root.translate_coords(win, 0, 0)
            fx, fy = pos.x - left, pos.y - top
        except error.XError:
            close_window(win)
            return

        hints = read_size_hints(win) or dict(SIZE_DEFAULTS)
        collapse_h, relaxed, key = collapse_plan(win, hints, g.height)
        try:
            win.set_wm_normal_hints(**relaxed)
            d.flush()
        except error.XError:
            close_window(win)
            return

        home = window_desktop(win)
        if home is None:
            home = current_desktop()
        close_anim = CloseAnim(win, g.width, g.height, fx, fy, hints, now,
                               collapse_h, key, home=home)
        close_anim.our_sig = size_sig(relaxed)
        self.close_anims[wid] = close_anim
        play_sfx(SFX_CLOSE)
        log("0x%x closing (reverse animation from %dx%d)", wid, g.width, g.height)

    # ------------------------------ events -----------------------------

    def on_event(self, ev):
        t = ev.type
        if t == X.CreateNotify:
            self.on_create(ev)
            return
        if t == X.PropertyNotify and ev.window.id == root.id:
            if ev.atom == NET_CLIENT_LIST:
                self.on_client_list()
            return
        if t == X.ButtonPress:
            wid = self.close_buttons.get(ev.window.id)
            if wid is not None:
                win = d.create_resource_object("window", wid)
                self.start_close(win)
                return

        win = getattr(ev, "window", None)
        if win is None:
            return
        wid = win.id

        if t == X.DestroyNotify:
            if wid in self.tracked:
                del self.tracked[wid]
            if wid in self.anims:
                del self.anims[wid]
            if wid in self.close_anims:
                del self.close_anims[wid]
            self.unregister_close_button(wid)
            if wid in self.close_buttons:
                client_wid = self.close_buttons.pop(wid)
                self.wid_to_btn.pop(client_wid, None)
            return

        close_anim = self.close_anims.get(wid)
        if close_anim is not None:
            if t == X.PropertyNotify and ev.atom == Xatom.WM_NORMAL_HINTS:
                close_anim.on_hints_changed()
            elif t == X.UnmapNotify:
                if not close_anim.hidden_by_us:
                    log("0x%x unmapped mid-close, letting go", wid)
                    del self.close_anims[wid]
                    self.unregister_close_button(wid)
            return

        anim = self.anims.get(wid)
        if anim is not None:
            self.on_anim_event(anim, ev)
            return

        rec = self.tracked.get(wid)
        if rec is None:
            return

        if t == X.ConfigureNotify:
            # Openbox only applies size hints to windows it manages, so a
            # pre-map ConfigureNotify is the app telling us, unfiltered,
            # how big it actually wants to be.
            if ev.width > 1 and ev.height > COLLAPSE_HEIGHT:
                rec.w, rec.h = ev.width, ev.height
        elif t == X.ReparentNotify:
            # Openbox pulling the client into its frame: proof that this is
            # a managed client and not one of Openbox's own frames, which
            # are also non-override-redirect children of root.
            rec.reparented = ev.parent.id != root.id
        elif t == X.PropertyNotify:
            if ev.atom in (NET_WM_WINDOW_TYPE, NET_WM_STATE, Xatom.WM_CLASS):
                was = rec.skip
                rec.skip = skip_reason(rec.win)
                if rec.skip and not was:
                    self.release(rec)
            elif ev.atom in (NET_FRAME_EXTENTS, WM_STATE):
                self.on_managed(rec)
        elif t == X.MapNotify:
            # Either we never asked for it to start hidden, or we were too
            # late; either way it is on screen now, so collapse it here.
            self.on_managed(rec, mapped=True)

    def on_anim_event(self, anim, ev):
        if ev.type == X.PropertyNotify and ev.atom == Xatom.WM_NORMAL_HINTS:
            if anim.settle_at is None:
                anim.on_hints_changed()
        elif ev.type == X.UnmapNotify:
            if anim.hidden_by_us:
                return          # our own blink
            log("0x%x withdrawn mid-animation, letting go", anim.wid)
            write_size_hints(anim.win, anim.hints)
            del self.anims[anim.wid]
        elif ev.type == X.DestroyNotify:
            del self.anims[anim.wid]
            self.unregister_close_button(anim.wid)

    def on_create(self, ev):
        """A new toplevel exists but is not mapped or managed yet."""
        if ev.override or ev.parent.id != root.id:
            return
        win = ev.window
        try:
            # StructureNotify tells us the size the app settles on and when
            # it is mapped; PropertyChange carries WM_STATE (the WM has
            # adopted it), WM_HINTS (our injection may need re-applying) and
            # the properties that decide whether to animate it at all.
            win.change_attributes(event_mask=X.PropertyChangeMask |
                                  X.StructureNotifyMask)
            d.sync()
        except error.XError:
            return
        rec = Tracked(win, ev.width, ev.height, time.monotonic())
        rec.skip = skip_reason(win)
        self.tracked[rec.wid] = rec
        self.preload(rec)

    # -------------------------- hidden preload -------------------------

    def preload(self, rec):
        """Ask for this window to be mapped minimised.

        Openbox then decorates and places it exactly as it normally would -
        placement is done on the real desktop at the real size, so nothing
        moves - but does not show it. Desktop parking would hide it just as
        well, but Openbox works out placement against the windows on the
        window's *own* desktop, so parking it first has it placed against
        the wrong desktop: on an empty park desktop a new xterm landed at
        x=854 where Openbox would have put it at x=0.
        """
        if not PRELOAD_HIDDEN or rec.skip or rec.started:
            return
        if park_desktop(current_desktop()) is None:
            return              # only one desktop: see reveal() for why
        hints = read_wm_hints(rec.win)
        if hints is None:
            # No WM_HINTS at all. Openbox's frame windows look like this,
            # and creating the property on someone else's window is not
            # worth the risk, so this one just gets animated on map.
            return
        if rec.wmh_sig is not None and hints == rec.wmh_sig:
            return                              # our own write, echoed back
        if wants_iconic(hints):
            rec.skip = "starts minimised"       # the app's wish, not ours
            return
        rec.wmh = hints
        ours = dict(hints)
        ours["flags"] = hints.get("flags", 0) | F_STATE
        ours["initial_state"] = STATE_ICONIC
        if write_wm_hints(rec.win, ours):
            rec.wmh_sig = ours
            log("0x%x will be mapped minimised", rec.wid)

    def release(self, rec):
        """Undo the preload. A window we asked to be hidden must never be
        left hidden, whether we lost interest in it or are shutting down."""
        if rec.wmh is not None:
            write_wm_hints(rec.win, rec.wmh)
            rec.wmh = None
            rec.wmh_sig = None
        if rec.parked and rec.home is not None:
            send_to_desktop(rec.win, rec.home)
            rec.parked = False
        if wm_state(rec.win) == STATE_ICONIC:
            try:
                rec.win.map()       # deiconify: back where the user can see it
                d.flush()
            except error.XError:
                pass
        activate(rec.win)

    # ---------------------------- animating ----------------------------

    def on_managed(self, rec, mapped=False):
        """Openbox has adopted the window: reparented, decorated, and placed
        at its full size. If we asked for it to be minimised it is also
        still invisible, which is the moment we want."""
        if rec.started or not rec.reparented:
            return
        if not mapped and wm_state(rec.win) is None:
            return
        hidden = (not mapped) and wm_state(rec.win) == STATE_ICONIC \
            and rec.wmh is not None
        rec.started = True
        del self.tracked[rec.wid]

        why = rec.skip or skip_reason(rec.win)
        if why is None and rec.h < MIN_TARGET_HEIGHT:
            why = "only %dpx tall" % rec.h
        if why:
            log("0x%x not animated (%s)", rec.wid, why)
            self.release(rec)
            self.register_close_button(rec.win)
            return

        hints = read_size_hints(rec.win) or dict(SIZE_DEFAULTS)
        collapse_h, relaxed, key = collapse_plan(rec.win, hints, rec.h)
        try:
            rec.win.set_wm_normal_hints(**relaxed)
            rec.win.configure(height=collapse_h)
            d.flush()
        except error.XError:
            self.release(rec)
            self.register_close_button(rec.win)
            return

        # The app's own WM_HINTS go back before it is ever shown, so nothing
        # of ours is on the window while it is animating.
        if rec.wmh is not None:
            write_wm_hints(rec.win, rec.wmh)
            rec.wmh = None

        home = rec.home if rec.home is not None else window_desktop(rec.win)
        if home is None:
            home = current_desktop()
        log("0x%x collapsed to %dpx while %s", rec.wid, collapse_h,
            "minimised" if hidden else "on screen")
        self.start(rec.win, rec.w, rec.h, hints, size_sig(relaxed),
                   collapse_h, key, shown=not hidden, home=home)
        self.register_close_button(rec.win)

    def on_client_list(self):
        """Fallback for windows the CreateNotify path missed: ones that
        existed before this script started, or that are being re-managed
        after having been withdrawn."""
        current = set(client_list())

        # Clean up any closed windows
        removed = set(self.wid_to_btn.keys()) - current
        for wid in removed:
            self.unregister_close_button(wid)
            if wid in self.anims:
                del self.anims[wid]
            if wid in self.close_anims:
                del self.close_anims[wid]

        for wid in current - self.known:
            if wid in self.anims or wid in self.tracked or wid in self.handled:
                continue
            win = d.create_resource_object("window", wid)
            why = skip_reason(win)
            if why:
                log("0x%x not animated (%s)", wid, why)
                self.register_close_button(win)
                continue
            try:
                g = win.get_geometry()
            except error.XError:
                continue
            if g.height < MIN_TARGET_HEIGHT:
                self.register_close_button(win)
                continue
            hints = read_size_hints(win) or dict(SIZE_DEFAULTS)
            collapse_h, relaxed, key = collapse_plan(win, hints, g.height)
            try:
                win.set_wm_normal_hints(**relaxed)
                win.configure(height=collapse_h)
                d.flush()
            except error.XError:
                self.register_close_button(win)
                continue
            log("0x%x animating (fallback path)", wid)
            self.start(win, g.width, g.height, hints, size_sig(relaxed),
                       collapse_h, key)
            self.register_close_button(win)

        for wid in current:
            if wid not in self.wid_to_btn:
                win = d.create_resource_object("window", wid)
                self.register_close_button(win)

        self.handled &= current
        self.known = current

    def start(self, win, target_w, target_h, hints, relaxed_sig,
              collapse_h=None, key=None, shown=True, home=None):
        now = time.monotonic()
        pos = target_position(win, target_w, target_h)
        if pos is None:
            write_size_hints(win, hints)
            return
        if home is None:
            home = window_desktop(win)
        anim = Anim(win, target_w, target_h, pos[0], pos[1], hints, now,
                    collapse_h, key, shown, home)
        anim.our_sig = relaxed_sig
        if not anim.send(*anim.rect(now)):
            write_size_hints(win, hints)
            return
        if not anim.pending:
            anim.set_visible(anim.visible_at(0.0))
        self.anims[anim.wid] = anim
        self.handled.add(anim.wid)
        play_sfx(SFX_OPEN)
        log("0x%x animating to %dx%d at %d,%d (%d flashes)", anim.wid,
            target_w, target_h, pos[0], pos[1], FLASH_COUNT)

    def step(self, now):
        for wid, anim in list(self.anims.items()):
            if anim.settle_at is not None:
                if now >= anim.settle_at and anim.settle(now):
                    del self.anims[wid]
                    self.register_close_button(anim.win)
                continue
            if now < anim.next_frame:
                continue
            if anim.pending:
                if not anim.reveal(now):
                    anim.next_frame = now + self.frame_interval
                    continue
            t = now - anim.t0
            if not anim.set_visible(anim.visible_at(t)):
                del self.anims[wid]      # window died mid-blink
                self.unregister_close_button(wid)
                continue
            rect = anim.rect(now)
            if rect is None:
                anim.finish()
                self.register_close_button(anim.win)
            elif not anim.send(*rect):
                del self.anims[wid]      # window died mid-animation
                self.unregister_close_button(wid)
            else:
                anim.next_frame = now + self.frame_interval

        for wid, anim in list(self.close_anims.items()):
            if now < anim.next_frame:
                continue
            t = now - anim.t0
            if not anim.set_visible(anim.visible_at(t)):
                del self.close_anims[wid]
                self.unregister_close_button(wid)
                continue
            rect = anim.rect(now)
            if rect is None:
                anim.close()
                del self.close_anims[wid]
                self.unregister_close_button(wid)
                log("0x%x closed", wid)
            elif not anim.send(*rect):
                del self.close_anims[wid]
                self.unregister_close_button(wid)
            else:
                anim.next_frame = now + self.frame_interval

    def sweep(self, now):
        """Windows created but never adopted - a hidden toolkit window, or
        an app that changed its mind. Undo anything we did to them."""
        for rec in [r for r in self.tracked.values() if now > r.deadline]:
            self.release(rec)
            del self.tracked[rec.wid]
            self.unregister_close_button(rec.wid)

    def next_deadline(self, now):
        times = []
        for anim in self.anims.values():
            if anim.settle_at is not None:
                times.append(anim.settle_at)
                continue
            times.append(anim.next_frame)
            # Blinks have to land on time even between animation frames.
            t = now - anim.t0
            if t < anim.flash_end:
                period = FLASH_ON + FLASH_OFF
                within = t % period
                nxt = FLASH_ON - within if within < FLASH_ON else period - within
                times.append(now + max(0.0, nxt))
        for anim in self.close_anims.values():
            times.append(anim.next_frame)
            t = now - anim.t0
            if anim.hold_end <= t < anim.flash_end:
                period = FLASH_ON + FLASH_OFF
                within = (t - anim.hold_end) % period
                nxt = FLASH_ON - within if within < FLASH_ON else period - within
                times.append(now + max(0.0, nxt))
        times.extend(r.deadline for r in self.tracked.values())
        return min(times) if times else None

    def restore_all(self):
        """Never leave a window collapsed, hidden, or with our hints on it."""
        for anim in list(self.anims.values()):
            log("0x%x restoring on exit", anim.wid)
            anim.abandon()
        self.anims.clear()
        for anim in list(self.close_anims.values()):
            log("0x%x restoring close anim on exit", anim.wid)
            anim.abandon()
        self.close_anims.clear()
        for rec in list(self.tracked.values()):
            self.release(rec)
        self.tracked.clear()
        try:
            d.sync()
        except error.XError:
            pass


# --------------------------------- main --------------------------------

def parse_args():
    global VERBOSE, ANIMATE_WIDTH, GROW_DURATION, HOLD_DURATION
    global COLLAPSE_HEIGHT, PRELOAD_HIDDEN, FLASH_COUNT, CLOSE_ANIM, PLAY_SFX, CENTER_WINDOWS

    ap = argparse.ArgumentParser(
        description="Reveal new Openbox windows as a titlebar, blink, then "
                    "grow them to full height; reverse on window close.")
    ap.add_argument("-v", "--verbose", action="store_true",
                    help="log what happens to every new window, on stderr")
    ap.add_argument("--flashes", type=int, metavar="N",
                    help="titlebar blinks before growing / before closing "
                         "(default %d, 0 for still animations)" % FLASH_COUNT)
    ap.add_argument("--width", action="store_true",
                    help="widen out from a sliver before growing down (and narrow down on close)")
    ap.add_argument("--duration", type=float, metavar="SEC",
                    help="grow-down / shrink-up time (default %.2f)" % GROW_DURATION)
    ap.add_argument("--hold", type=float, metavar="SEC",
                    help="pause on the titlebar after the last blink "
                         "(default %.2f)" % HOLD_DURATION)
    ap.add_argument("--collapsed-height", type=int, metavar="PX",
                    help="client height while collapsed (default %d)"
                         % COLLAPSE_HEIGHT)
    ap.add_argument("--no-preload", action="store_true",
                    help="don't ask windows to start minimised; they are "
                         "then collapsed once already on screen, which "
                         "flicks the full-size border past first")
    ap.add_argument("--no-close-anim", action="store_true",
                    help="don't reverse animation on X button press")
    ap.add_argument("--no-dialogs", action="store_true",
                    help="don't animate dialog windows (e.g. LXDE Run dialog)")
    ap.add_argument("--no-sfx", action="store_true",
                    help="disable sound effects on open and close")
    ap.add_argument("--no-center", action="store_true",
                    help="don't center new windows in the middle of the screen")
    ap.add_argument("--force", action="store_true",
                    help="run even if window manager is not detected as Openbox/LXDE")
    args = ap.parse_args()

    VERBOSE = args.verbose
    ANIMATE_WIDTH = args.width or ANIMATE_WIDTH
    PRELOAD_HIDDEN = PRELOAD_HIDDEN and not args.no_preload
    CLOSE_ANIM = not args.no_close_anim
    PLAY_SFX = not args.no_sfx
    CENTER_WINDOWS = not args.no_center
    if args.no_dialogs:
        ANIMATE_TYPES = ("_NET_WM_WINDOW_TYPE_NORMAL",)
        ANIMATE_TYPE_ATOMS.clear()
        ANIMATE_TYPE_ATOMS.update(d.intern_atom(n) for n in ANIMATE_TYPES)
    if args.flashes is not None:
        FLASH_COUNT = max(0, args.flashes)
    if args.duration is not None:
        GROW_DURATION = max(0.0, args.duration)
    if args.hold is not None:
        HOLD_DURATION = max(0.0, args.hold)
    if args.collapsed_height is not None:
        COLLAPSE_HEIGHT = max(1, args.collapsed_height)
    return args


def main():
    args = parse_args()

    if not args.force and not is_openbox_or_lxde():
        log("WM/session is not Openbox or LXDE; exiting")
        return

    if not acquire_single_instance_lock():
        log("another instance is already running; exiting")
        return

    boot = Boot()

    root.change_attributes(event_mask=X.PropertyChangeMask |
                           X.SubstructureNotifyMask)
    d.sync()   # the mask has to be live before the next window is created

    # Self-pipe, so a signal breaks out of select() at once and the cleanup
    # below always runs instead of at the next animation frame.
    rfd, wfd = os.pipe()
    os.set_blocking(rfd, False)
    os.set_blocking(wfd, False)
    signal.set_wakeup_fd(wfd)
    stopping = []
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: stopping.append(True))

    xfd = d.fileno()
    log("watching for new windows (preload=%s, flashes=%d, grow=%.2fs)",
        PRELOAD_HIDDEN, FLASH_COUNT, GROW_DURATION)
    try:
        while not stopping:
            now = time.monotonic()
            deadline = boot.next_deadline(now)
            timeout = None if deadline is None else max(0.0, deadline - now)
            try:
                readable = select.select([xfd, rfd], [], [], timeout)[0]
            except (OSError, ValueError, InterruptedError):
                readable = []
            if rfd in readable:
                try:
                    os.read(rfd, 64)
                except OSError:
                    pass
            while d.pending_events():
                try:
                    boot.on_event(d.next_event())
                except error.XError as e:
                    log("event handling error: %s", e.__class__.__name__)
            now = time.monotonic()
            boot.step(now)
            boot.sweep(now)
    finally:
        signal.set_wakeup_fd(-1)
        boot.restore_all()
        log("stopped")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
    except error.DisplayConnectionError as e:
        sys.exit("windowboot: cannot open display: %s" % e)
    except error.ConnectionClosedError:
        pass   # X server went away, session is ending
