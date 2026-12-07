#!/usr/bin/env python3
"""
3Blue1Brown-style animated video generator for Alpern's Symmetric Rendezvous on the Line.

Simulates two indistinguishable players starting at distance 2 (x_A(0) = -1, x_B(0) = +1)
running the formally verified optimal L = 27 Markovian renewal strategy
(`Certificates/strategy_L27_425275.txt`, 5,500 blocks, E[T] = 4.252753603048).

Features:
  - 1920x1080 HD output at 30 fps (configurable) with authentic 3Blue1Brown palette,
    STIX / Computer Modern LaTeX typography, analytical SDF neon-glow worldlines,
    and smooth Hermite easing.
  - Pixel-aligned 1D real line (top) linked directly to 2D space-time worldlines (bottom-left)
    with translucent distance ribbon (purple lockstep d=2, coral red wrong-way break d=4).
  - Live 27-step strategy DNA ribbon showing independent coin-flip orientations and
    exact matching/diverging moves as they unfold.
  - Exact meeting-time distribution P(T = t) (computed over all 5,500^2 * 4 = 121M weighted pairs)
    with live survival probability P(T >= t) tracker.
  - Optional soft, warm synthesized audio cues (felt-marimba ticks & harmonic rendezvous chime).

Usage examples:
  # Generate both default videos (typical seed=42, unlucky seed=37799):
  python3 render_rendezvous_video.py --both

  # Custom single seed:
  python3 render_rendezvous_video.py --seed 42 --output typical.mp4
  python3 render_rendezvous_video.py --seed 37799 --output unlucky.mp4 --hist-scale log

  # Find a random seed with meeting time in [20, 25]:
  python3 render_rendezvous_video.py --find-range 20 25

  # Export keyframe PNG previews only (fast layout check):
  python3 render_rendezvous_video.py --seed 37799 --preview-dir /tmp/prev_long

Dependencies:
  pip install numpy pillow matplotlib imageio-ffmpeg
"""

from __future__ import annotations

import argparse
import bisect
import io
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
import wave
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image, ImageDraw, ImageFilter, ImageFont

# ---------------------------------------------------------------------------
# Paths & exact L=27 distribution constants (all 5,500^2 * 4 weighted pairs)
# ---------------------------------------------------------------------------

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
SR_DIR = os.path.dirname(SCRIPT_DIR)
DEFAULT_STRATEGY = os.path.join(SR_DIR, "Certificates", "strategy_L27_425275.txt")
DEFAULT_VIDEO_DIR = os.path.join(SR_DIR, "Videos")

DEFAULT_EXACT_D_L27 = 1_000_000_000_006
DEFAULT_EXACT_K_L27 = 5500
DEFAULT_EXACT_PMF_L27 = [
    0.2500000000,  # t = 1  (exact 1/4 from (+,-))
    0.0896090037,  # t = 2
    0.1381841474,  # t = 3
    0.0942616811,  # t = 4
    0.1275275165,  # t = 5
    0.1125681703,  # t = 6
    0.0642412063,  # t = 7
    0.0383619731,  # t = 8
    0.0262199406,  # t = 9
    0.0176508368,  # t = 10
    0.0127805318,  # t = 11
    0.0083283851,  # t = 12
    0.0061971772,  # t = 13
    0.0044172211,  # t = 14
    0.0030563609,  # t = 15
    0.0020512312,  # t = 16
    0.0013819207,  # t = 17
    0.0009563011,  # t = 18
    0.0006666217,  # t = 19
    0.0004511857,  # t = 20
    0.0003219148,  # t = 21
    0.0002228398,  # t = 22
    0.0001546450,  # t = 23
    0.0001111451,  # t = 24
    0.0000758435,  # t = 25
    0.0000525828,  # t = 26
    0.0000000000,  # t = 27
]
DEFAULT_EXACT_Q_L27 = 0.0001496169
DEFAULT_EXACT_MEAN_L27 = 4.252753603048

# ---------------------------------------------------------------------------
# 3Blue1Brown / Manim Color Palette
# ---------------------------------------------------------------------------

BG_CENTER = np.array([18.0, 23.0, 36.0], dtype=np.float32)   # #121724
BG_EDGE = np.array([7.0, 9.0, 15.0], dtype=np.float32)       # #07090F
CARD_BG = (15, 20, 32, 232)
CARD_BG_INNER = (20, 27, 43, 235)
CARD_BORDER = (52, 68, 98, 220)
GRID_COLOR = (34, 44, 66)
AXIS_COLOR = (130, 148, 178)

# Players
ALICE_RGB = (88, 196, 221)       # Manim BLUE_C #58C4DD
ALICE_CORE = (210, 246, 255)
ALICE_DARK = (32, 92, 118)

BOB_RGB = (242, 178, 94)         # Manim GOLD_C #F2B25E
BOB_CORE = (255, 241, 208)
BOB_DARK = (135, 88, 34)

# Accents
MEET_TEAL = (92, 208, 179)       # Manim TEAL_C #5CD0B3
MEET_GOLD = (255, 234, 128)      # Manim YELLOW_B #FFEA80
MEET_GREEN = (131, 193, 103)     # Manim GREEN_C #83C167
WARN_RED = (252, 98, 85)         # Manim RED_C #FC6255
LOCK_PURPLE = (154, 114, 172)    # Manim PURPLE_C #9A72AC
YELLOW_C = (247, 211, 84)        # Manim YELLOW_C #F7D354

TEXT_MAIN = (238, 242, 248)
TEXT_SUB = (158, 174, 200)
TEXT_DIM = (102, 118, 145)

# ---------------------------------------------------------------------------
# Easing / Rate Functions (Manim-inspired)
# ---------------------------------------------------------------------------

def clamp(x: float, lo: float = 0.0, hi: float = 1.0) -> float:
    return lo if x < lo else (hi if x > hi else x)


def smooth(t: float) -> float:
    """Classic Manim sigmoid-like C2 quintic smoothstep."""
    t = clamp(t)
    return t * t * t * (t * (t * 6.0 - 15.0) + 10.0)


def ease_out_cubic(t: float) -> float:
    t = clamp(t)
    return 1.0 - (1.0 - t) ** 3


def ease_out_back(t: float, s: float = 1.45) -> float:
    t = clamp(t) - 1.0
    return 1.0 + t * t * ((s + 1.0) * t + s)


def ease_in_out_quad(t: float) -> float:
    t = clamp(t)
    return 2.0 * t * t if t < 0.5 else 1.0 - (-2.0 * t + 2.0) ** 2 / 2.0


def walk_step_ease(t: float) -> float:
    """Physical unit-speed glide with subtle rounded acceleration at endpoints."""
    t = clamp(t)
    return 0.45 * t + 0.55 * smooth(t)


# ---------------------------------------------------------------------------
# Strategy Loader & Exact Integer-Weighted Simulator
# ---------------------------------------------------------------------------

@dataclass
class BlockDraw:
    block_num: int
    dir_a: int      # +1 (Right) or -1 (Left)
    dir_b: int
    idx_a: int
    idx_b: int
    prob_a: float
    prob_b: float
    word_a: str
    word_b: str
    lcp: int        # longest common prefix of word_a and word_b


@dataclass
class RunResult:
    seed: int
    block_len: int
    num_blocks_in_support: int
    total_weight: int
    meet_time: int
    meet_pos: int
    path_a: List[int]
    path_b: List[int]
    dists: List[int]
    draws: List[BlockDraw]
    pmf: List[float]          # exact or MC P(T = t) for t = 1..L
    q_unmet: float            # P(T > L)
    expected_time: float      # E[T]
    pmf_is_exact: bool


def load_strategy(path: str) -> Tuple[List[int], List[str], List[int], int, int]:
    weights: List[int] = []
    blocks: List[str] = []
    cum: List[int] = []
    total = 0
    block_len = -1
    with open(path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if len(parts) < 2:
                continue
            pstr, word = parts[0], parts[1]
            if "." in pstr:
                ip, frac = pstr.split(".", 1)
            else:
                ip, frac = pstr, ""
            frac = (frac + "0" * 12)[:12]
            wi = int(ip) * 10**12 + int(frac)
            if wi <= 0:
                continue
            if block_len < 0:
                block_len = len(word)
            elif len(word) != block_len:
                raise ValueError(f"Inconsistent block length in {path}")
            weights.append(wi)
            blocks.append(word)
            total += wi
            cum.append(total)
    if not blocks:
        raise ValueError(f"No blocks loaded from {path}")
    return weights, blocks, cum, total, block_len


def estimate_pmf_mc(
    blocks: List[str], cum: List[int], total: int, L: int, samples: int = 80_000
) -> Tuple[List[float], float, float]:
    rng = random.Random(1234567)
    counts = [0] * (L + 2)
    for _ in range(samples):
        da = 1 if rng.randrange(2) == 0 else -1
        db = 1 if rng.randrange(2) == 0 else -1
        wa = blocks[bisect.bisect_right(cum, rng.randrange(total))]
        wb = blocks[bisect.bisect_right(cum, rng.randrange(total))]
        xa, xb = -1, 1
        met = 0
        for st in range(L):
            xa += da * (1 if wa[st] == "+" else -1)
            xb += db * (1 if wb[st] == "+" else -1)
            if xa == xb:
                met = st + 1
                break
        counts[met if met else L + 1] += 1
    pmf = [counts[t] / samples for t in range(1, L + 1)]
    q = counts[L + 1] / samples
    mean_cap = sum((t + 1) * pmf[t] for t in range(L))
    mean = (mean_cap + L * q) / max(1.0 - q, 1e-12)
    return pmf, q, mean


def simulate_run(strategy_path: str, seed: int, max_blocks: int = 12) -> RunResult:
    weights, blocks, cum, total, L = load_strategy(strategy_path)
    rng = random.Random(seed)
    xa, xb = -1, 1
    path_a = [xa]
    path_b = [xb]
    draws: List[BlockDraw] = []

    met_time = -1
    for blk in range(max_blocks):
        da = 1 if rng.randrange(2) == 0 else -1
        db = 1 if rng.randrange(2) == 0 else -1
        ia = bisect.bisect_right(cum, rng.randrange(total))
        ib = bisect.bisect_right(cum, rng.randrange(total))
        wa, wb = blocks[ia], blocks[ib]
        lcp = 0
        while lcp < L and wa[lcp] == wb[lcp]:
            lcp += 1
        draws.append(BlockDraw(
            block_num=blk + 1,
            dir_a=da, dir_b=db,
            idx_a=ia, idx_b=ib,
            prob_a=weights[ia] / total,
            prob_b=weights[ib] / total,
            word_a=wa, word_b=wb,
            lcp=lcp,
        ))
        for st in range(L):
            xa += da * (1 if wa[st] == "+" else -1)
            xb += db * (1 if wb[st] == "+" else -1)
            path_a.append(xa)
            path_b.append(xb)
            if xa == xb:
                met_time = len(path_a) - 1
                break
        if met_time > 0:
            break

    if met_time < 0:
        raise RuntimeError(f"Seed {seed} did not meet within {max_blocks} blocks!")

    dists = [abs(b - a) for a, b in zip(path_a, path_b)]

    if L == 27 and len(blocks) == DEFAULT_EXACT_K_L27 and total == DEFAULT_EXACT_D_L27:
        pmf = list(DEFAULT_EXACT_PMF_L27)
        q_unmet = DEFAULT_EXACT_Q_L27
        expected_time = DEFAULT_EXACT_MEAN_L27
        exact = True
    else:
        pmf, q_unmet, expected_time = estimate_pmf_mc(blocks, cum, total, L)
        exact = False

    return RunResult(
        seed=seed,
        block_len=L,
        num_blocks_in_support=len(blocks),
        total_weight=total,
        meet_time=met_time,
        meet_pos=path_a[-1],
        path_a=path_a,
        path_b=path_b,
        dists=dists,
        draws=draws,
        pmf=pmf,
        q_unmet=q_unmet,
        expected_time=expected_time,
        pmf_is_exact=exact,
    )


def survival_prob(run: RunResult, t_int: int) -> float:
    """Exact P(T >= t_int) under the i.i.d. renewal distribution."""
    if t_int <= 1:
        return 1.0
    L = run.block_len
    full_blocks = (t_int - 1) // L
    rem = (t_int - 1) % L
    prob_within = sum(run.pmf[:rem])
    return (run.q_unmet ** full_blocks) * max(0.0, 1.0 - prob_within)


def point_prob(run: RunResult, t_int: int) -> float:
    """Exact P(T == t_int) under the i.i.d. renewal distribution."""
    if t_int < 1:
        return 0.0
    L = run.block_len
    blk = (t_int - 1) // L
    idx = (t_int - 1) % L
    return (run.q_unmet ** blk) * run.pmf[idx]


# ---------------------------------------------------------------------------
# Font & Cached LaTeX MathText Helper
# ---------------------------------------------------------------------------

class FontPack:
    def __init__(self) -> None:
        mpl_ttf = os.path.join(os.path.dirname(matplotlib.__file__), "mpl-data", "fonts", "ttf")
        self.serif_reg = self._pick([
            os.path.join(mpl_ttf, "STIXGeneral.ttf"),
            os.path.join(mpl_ttf, "DejaVuSerif.ttf"),
            "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf",
        ])
        self.serif_bold = self._pick([
            os.path.join(mpl_ttf, "STIXGeneralBol.ttf"),
            os.path.join(mpl_ttf, "DejaVuSerif-Bold.ttf"),
            "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf",
        ])
        self.serif_ital = self._pick([
            os.path.join(mpl_ttf, "STIXGeneralItalic.ttf"),
            os.path.join(mpl_ttf, "DejaVuSerif-Italic.ttf"),
            self.serif_reg,
        ])
        self.sans_reg = self._pick([
            os.path.join(mpl_ttf, "DejaVuSans.ttf"),
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        ])
        self.sans_bold = self._pick([
            os.path.join(mpl_ttf, "DejaVuSans-Bold.ttf"),
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        ])
        self.mono_bold = self._pick([
            os.path.join(mpl_ttf, "DejaVuSansMono-Bold.ttf"),
            "/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf",
        ])
        self.mono_reg = self._pick([
            os.path.join(mpl_ttf, "DejaVuSansMono.ttf"),
            "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf",
        ])
        self._cache: Dict[Tuple[str, int], ImageFont.FreeTypeFont] = {}
        self._math_cache: Dict[Tuple[str, int, str], Image.Image] = {}

    @staticmethod
    def _pick(paths: List[str]) -> str:
        for p in paths:
            if os.path.exists(p):
                return p
        raise FileNotFoundError(f"None of font paths found: {paths}")

    def get(self, style: str, size: int) -> ImageFont.FreeTypeFont:
        key = (style, size)
        if key not in self._cache:
            path_map = {
                "serif": self.serif_reg,
                "serif_b": self.serif_bold,
                "serif_i": self.serif_ital,
                "sans": self.sans_reg,
                "sans_b": self.sans_bold,
                "mono": self.mono_reg,
                "mono_b": self.mono_bold,
            }
            self._cache[key] = ImageFont.truetype(path_map[style], size)
        return self._cache[key]

    def math_img(self, tex: str, fontsize: int, color_hex: str = "#EEF2F8", dpi: int = 180) -> Image.Image:
        """Render a crisp Computer Modern mathtext expression to a tight RGBA PIL image."""
        key = (tex, fontsize, color_hex)
        if key in self._math_cache:
            return self._math_cache[key]
        plt.rcParams["mathtext.fontset"] = "cm"
        fig = plt.figure(figsize=(0.1, 0.1), dpi=dpi)
        fig.patch.set_alpha(0.0)
        fig.text(0.0, 0.0, tex, fontsize=fontsize, color=color_hex)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=dpi, transparent=True, bbox_inches="tight", pad_inches=0.04)
        plt.close(fig)
        buf.seek(0)
        img = Image.open(buf).convert("RGBA")
        bbox = img.getbbox()
        if bbox:
            img = img.crop(bbox)
        self._math_cache[key] = img
        return img


# ---------------------------------------------------------------------------
# Fast Analytical Anti-Aliased SDF & Glow Primitives (NumPy float/uint8)
# ---------------------------------------------------------------------------

def make_vignette_bg(w: int, h: int) -> np.ndarray:
    """Deep 3Blue1Brown slate gradient with subtle radial spotlight & faint grid."""
    yy, xx = np.mgrid[0:h, 0:w].astype(np.float32)
    nx = (xx - w * 0.48) / (w * 0.62)
    ny = (yy - h * 0.36) / (h * 0.68)
    r2 = np.clip(nx * nx + ny * ny, 0.0, 1.45)
    t = np.clip(r2 ** 0.72, 0.0, 1.0)[..., None]
    bg = BG_CENTER * (1.0 - t) + BG_EDGE * t
    # Subtle faint blue nebula tint behind upper number line
    ny_line = (yy - 246.0) / 170.0
    nx_line = (xx - w * 0.36) / (w * 0.48)
    glow = np.exp(-(nx_line * nx_line + ny_line * ny_line)) * 7.5
    bg[..., 0] += glow * 0.35
    bg[..., 1] += glow * 0.75
    bg[..., 2] += glow * 1.15
    return np.clip(bg, 0, 255).astype(np.uint8)


def make_radial_glow(radius: int, rgb: Tuple[int, int, int], power: float = 2.2, peak: float = 1.0) -> Image.Image:
    """Create a silky circular radial glow RGBA sprite of size (2r+1, 2r+1)."""
    sz = 2 * radius + 1
    yy, xx = np.mgrid[-radius:radius + 1, -radius:radius + 1].astype(np.float32)
    d = np.sqrt(xx * xx + yy * yy) / max(radius, 1)
    a = np.clip(1.0 - d, 0.0, 1.0) ** power * peak
    # Smooth Gaussian tail blend for zero visible ring cutoff
    g = np.exp(-3.6 * d * d) * np.clip(1.0 - d, 0.0, 1.0) * peak
    alpha = np.clip(0.55 * a + 0.45 * g, 0.0, 1.0)
    arr = np.zeros((sz, sz, 4), dtype=np.uint8)
    arr[..., 0] = rgb[0]
    arr[..., 1] = rgb[1]
    arr[..., 2] = rgb[2]
    arr[..., 3] = (alpha * 255.0).astype(np.uint8)
    return Image.fromarray(arr, mode="RGBA")


def blend_sprite_add(canvas: np.ndarray, sprite_rgba: np.ndarray, cx: float, cy: float, strength: float = 1.0) -> None:
    """Additive glow composite of an RGBA sprite centered at (cx, cy) onto uint8 RGB canvas."""
    if strength <= 0.005:
        return
    h, w, _ = canvas.shape
    sh, sw, _ = sprite_rgba.shape
    x0 = int(round(cx)) - sw // 2
    y0 = int(round(cy)) - sh // 2
    sx0 = max(0, -x0)
    sy0 = max(0, -y0)
    dx0 = max(0, x0)
    dy0 = max(0, y0)
    cw = min(sw - sx0, w - dx0)
    ch = min(sh - sy0, h - dy0)
    if cw <= 0 or ch <= 0:
        return
    sp = sprite_rgba[sy0:sy0 + ch, sx0:sx0 + cw]
    a = (sp[..., 3:4].astype(np.float32) / 255.0) * strength
    dst = canvas[dy0:dy0 + ch, dx0:dx0 + cw].astype(np.float32)
    dst += sp[..., :3].astype(np.float32) * a
    canvas[dy0:dy0 + ch, dx0:dx0 + cw] = np.clip(dst, 0.0, 255.0).astype(np.uint8)


def draw_glow_capsule(
    canvas: np.ndarray,
    x1: float, y1: float, x2: float, y2: float,
    rgb: Tuple[int, int, int],
    core_rgb: Optional[Tuple[int, int, int]] = None,
    width: float = 2.4,
    glow_radius: float = 11.0,
    glow_strength: float = 0.42,
    alpha: float = 1.0,
) -> None:
    """Analytical SDF anti-aliased glowing line segment with round caps on uint8 RGB canvas."""
    if alpha <= 0.004:
        return
    h, w, _ = canvas.shape
    pad = int(math.ceil(width + glow_radius + 2.0))
    bx0 = max(0, int(math.floor(min(x1, x2))) - pad)
    by0 = max(0, int(math.floor(min(y1, y2))) - pad)
    bx1 = min(w, int(math.ceil(max(x1, x2))) + pad + 1)
    by1 = min(h, int(math.ceil(max(y1, y2))) + pad + 1)
    if bx1 <= bx0 or by1 <= by0:
        return

    yy, xx = np.mgrid[by0:by1, bx0:bx1].astype(np.float32)
    vx = x2 - x1
    vy = y2 - y1
    len2 = vx * vx + vy * vy
    if len2 < 1e-6:
        dist = np.sqrt((xx - x1) ** 2 + (yy - y1) ** 2)
    else:
        proj = np.clip(((xx - x1) * vx + (yy - y1) * vy) / len2, 0.0, 1.0)
        dx = xx - (x1 + proj * vx)
        dy = yy - (y1 + proj * vy)
        dist = np.sqrt(dx * dx + dy * dy)

    dst = canvas[by0:by1, bx0:bx1].astype(np.float32)
    col = np.array(rgb, dtype=np.float32)

    # Outer additive neon glow
    if glow_radius > 0.5 and glow_strength > 0.0:
        g = np.exp(-((np.maximum(dist - width * 0.5, 0.0)) / (glow_radius * 0.42)) ** 1.65)
        g *= np.clip(1.0 - dist / (width + glow_radius + 1.0), 0.0, 1.0)
        dst += col * (g[..., None] * (glow_strength * alpha))

    # Crisp anti-aliased body stroke
    cov = np.clip(width * 0.5 + 0.65 - dist, 0.0, 1.0) * alpha
    dst = dst * (1.0 - cov[..., None]) + col * cov[..., None]

    # Hot inner specular core (signature 3b1b luminous stroke)
    if core_rgb is not None and width >= 2.0:
        ccol = np.array(core_rgb, dtype=np.float32)
        ccov = np.clip(width * 0.22 + 0.35 - dist, 0.0, 1.0) * (0.65 * alpha)
        dst = dst * (1.0 - ccov[..., None]) + ccol * ccov[..., None]

    canvas[by0:by1, bx0:bx1] = np.clip(dst, 0.0, 255.0).astype(np.uint8)


def draw_aa_circle(
    canvas: np.ndarray,
    cx: float, cy: float, radius: float,
    rgb: Tuple[int, int, int],
    alpha: float = 1.0,
    ring_width: Optional[float] = None,
    additive: bool = False,
) -> None:
    """Analytical SDF anti-aliased filled circle or ring on uint8 RGB canvas."""
    if alpha <= 0.004 or radius <= 0.1:
        return
    h, w, _ = canvas.shape
    extra = (ring_width * 0.5 if ring_width else 0.0) + 2.0
    bx0 = max(0, int(math.floor(cx - radius - extra)))
    by0 = max(0, int(math.floor(cy - radius - extra)))
    bx1 = min(w, int(math.ceil(cx + radius + extra)) + 1)
    by1 = min(h, int(math.ceil(cy + radius + extra)) + 1)
    if bx1 <= bx0 or by1 <= by0:
        return
    yy, xx = np.mgrid[by0:by1, bx0:bx1].astype(np.float32)
    dist = np.sqrt((xx - cx) ** 2 + (yy - cy) ** 2)
    if ring_width is None:
        cov = np.clip(radius + 0.65 - dist, 0.0, 1.0) * alpha
    else:
        cov = np.clip(ring_width * 0.5 + 0.65 - np.abs(dist - radius), 0.0, 1.0) * alpha
    dst = canvas[by0:by1, bx0:bx1].astype(np.float32)
    col = np.array(rgb, dtype=np.float32)
    if additive:
        dst += col * cov[..., None]
    else:
        dst = dst * (1.0 - cov[..., None]) + col * cov[..., None]
    canvas[by0:by1, bx0:bx1] = np.clip(dst, 0.0, 255.0).astype(np.uint8)


def make_walker_sprite(
    rgb: Tuple[int, int, int], core: Tuple[int, int, int], scale: int = 3
) -> Image.Image:
    """Supersampled minimalist 3Blue1Brown-style stylized person silhouette beacon."""
    W, H = 76, 98
    im = Image.new("RGBA", (W * scale, H * scale), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    s = scale
    cx = (W * s) // 2

    # Soft outer rim & sleek rounded shoulders/body
    body_box = [cx - 18 * s, 39 * s, cx + 18 * s, 88 * s]
    d.rounded_rectangle(body_box, radius=16 * s, fill=(*rgb, 240), outline=(*core, 240), width=max(2, int(2.2 * s)))
    # Subtle tapered leg gap notch at bottom
    d.polygon([
        (cx - 4 * s, 89 * s), (cx + 4 * s, 89 * s),
        (cx, 73 * s),
    ], fill=(12, 16, 26, 210))

    # Inner body sheen
    sheen_box = [cx - 11 * s, 45 * s, cx - 2 * s, 68 * s]
    d.rounded_rectangle(sheen_box, radius=5 * s, fill=(*core, 75))

    # Head circle with crisp luminous border
    hr = 13.5 * s
    hy = 22.5 * s
    d.ellipse([cx - hr, hy - hr, cx + hr, hy + hr],
              fill=(*rgb, 250), outline=(*core, 255), width=max(2, int(2.2 * s)))
    # Tiny specular dot on head
    d.ellipse([cx - 6.5 * s, hy - 7.5 * s, cx - 1.5 * s, hy - 2.5 * s], fill=(*core, 165))

    return im.resize((W, H), Image.Resampling.LANCZOS)


def paste_rgba_alpha(base: Image.Image, overlay: Image.Image, xy: Tuple[int, int], alpha: float = 1.0) -> None:
    if alpha <= 0.004:
        return
    a_ch = overlay.getchannel("A")
    if alpha < 0.996:
        a_ch = a_ch.point(lambda v: int(v * alpha))
    if base.mode == "RGB":
        base.paste(overlay, xy, mask=a_ch)
    else:
        ov = overlay.copy()
        ov.putalpha(a_ch)
        base.alpha_composite(ov, dest=xy)


def draw_text_centered(
    draw: ImageDraw.ImageDraw, cx: float, cy: float, text: str,
    font: ImageFont.FreeTypeFont, fill: Tuple[int, ...], anchor: str = "mm"
) -> None:
    draw.text((cx, cy), text, font=font, fill=fill, anchor=anchor)


# ---------------------------------------------------------------------------
# Dynamic Step-Pacing Timeline Builder
# ---------------------------------------------------------------------------

@dataclass
class Timeline:
    t_title_end: float        # end of pure title card
    t_title_fade: float       # crossfade complete into stage
    t_setup_end: float        # stage elements & coin-flips fully settled
    step_starts: List[float]  # len T: wall-clock start of step k (1-indexed -> idx k-1)
    step_move_ends: List[float]  # len T: wall-clock end of glide for step k
    step_ends: List[float]    # len T: wall-clock end of pause beat after step k
    t_meet: float             # exact moment players collide
    t_outro_start: float      # summary card fades in
    t_fade_out: float         # fade to black begins
    total_dur: float          # total video duration (seconds)


def build_timeline(run: RunResult) -> Timeline:
    T = run.meet_time
    t_title_end = 2.4
    t_title_fade = 3.1
    t_setup_end = 6.2

    step_starts: List[float] = []
    step_move_ends: List[float] = []
    step_ends: List[float] = []
    cur = t_setup_end

    for k in range(1, T + 1):
        d_prev = run.dists[k - 1]
        d_cur = run.dists[k]
        is_final = (k == T)
        is_wrong_break = (d_cur > d_prev)

        if T <= 8:
            # Short typical run: unhurried, super readable
            if is_final:
                move_d, pause_d = 1.25, 0.35
            elif is_wrong_break:
                move_d, pause_d = 1.15, 0.55
            else:
                move_d, pause_d = 1.00, 0.45
        elif T <= 15:
            if is_final:
                move_d, pause_d = 1.25, 0.30
            elif is_wrong_break:
                move_d, pause_d = 0.95, 0.45
            elif k <= 4:
                move_d, pause_d = 0.78, 0.30
            else:
                move_d, pause_d = 0.58, 0.20
        else:
            # Long unlucky run (20-27+ steps): dramatic 3b1b rhythm!
            if is_final:
                move_d, pause_d = 1.35, 0.30
            elif is_wrong_break:
                # Slow down so viewers feel the gut-punch divergence!
                move_d, pause_d = 0.92, 0.55
            elif d_prev > 2 and d_cur == 2:
                move_d, pause_d = 0.68, 0.26
            elif k <= 4:
                move_d, pause_d = 0.70, 0.26
            elif k == 5:
                move_d, pause_d = 0.62, 0.22
            elif k >= T - 2:
                move_d, pause_d = 0.72, 0.28
            elif k < T and run.dists[k + 1] > run.dists[k]:
                # Slight breath right before first wrong-way break
                move_d, pause_d = 0.58, 0.26
            else:
                # Hypnotic parallel lockstep acceleration
                move_d, pause_d = 0.40, 0.12

        step_starts.append(cur)
        step_move_ends.append(cur + move_d)
        step_ends.append(cur + move_d + pause_d)
        cur += move_d + pause_d

    t_meet = step_move_ends[-1]
    t_outro_start = t_meet + 1.05
    t_fade_out = t_outro_start + 4.35
    total_dur = t_fade_out + 0.85
    return Timeline(
        t_title_end=t_title_end,
        t_title_fade=t_title_fade,
        t_setup_end=t_setup_end,
        step_starts=step_starts,
        step_move_ends=step_move_ends,
        step_ends=step_ends,
        t_meet=t_meet,
        t_outro_start=t_outro_start,
        t_fade_out=t_fade_out,
        total_dur=total_dur,
    )


def eval_sim_time(tl: Timeline, wall_t: float) -> Tuple[float, int, float, bool]:
    """
    Map wall-clock time to:
      sim_t        : continuous simulation time in [0, T] (with eased within-step motion)
      active_step  : 1-based step currently executing (or last completed step; 0 before walk)
      step_pulse   : impulse in [0, 1] peaking right as an integer step lands
      has_met      : True once wall_t >= tl.t_meet
    """
    T = len(tl.step_starts)
    if wall_t <= tl.step_starts[0]:
        return 0.0, 0, 0.0, False
    if wall_t >= tl.t_meet:
        dt = wall_t - tl.t_meet
        return float(T), T, math.exp(-dt * 4.0), True

    for i in range(T):
        s0 = tl.step_starts[i]
        sm = tl.step_move_ends[i]
        s1 = tl.step_ends[i]
        if wall_t < sm:
            u = (wall_t - s0) / max(sm - s0, 1e-6)
            return i + walk_step_ease(u), i + 1, 0.0, False
        if wall_t < s1:
            dt = wall_t - sm
            return float(i + 1), i + 1, math.exp(-dt * 7.5), False
    return float(T), T, 0.0, True


# ---------------------------------------------------------------------------
# Soft, Warm 3Blue1Brown-Style Synthesized Audio Track
# ---------------------------------------------------------------------------

def synthesize_audio(run: RunResult, tl: Timeline, wav_path: str, sr: int = 44100) -> None:
    """Synthesize subtle felt-marimba step ticks, wrong-way pulse, and warm rendezvous chime."""
    n = int(math.ceil(tl.total_dur * sr))
    buf_l = np.zeros(n, dtype=np.float32)
    buf_r = np.zeros(n, dtype=np.float32)

    def add_tone(t0: float, freq: float, dur: float, amp: float, pan: float = 0.0,
                 decay: float = 9.0, h2: float = 0.16, h3: float = 0.04) -> None:
        i0 = int(t0 * sr)
        length = int(dur * sr)
        if i0 >= n or length <= 0:
            return
        i1 = min(n, i0 + length)
        tt = np.arange(i1 - i0, dtype=np.float32) / sr
        attack = np.clip(tt / 0.008, 0.0, 1.0)
        env = attack * np.exp(-decay * tt) * np.clip((dur - tt) / 0.02, 0.0, 1.0)
        sig = (
            np.sin(2.0 * math.pi * freq * tt)
            + h2 * np.sin(4.0 * math.pi * freq * tt)
            + h3 * np.sin(6.0 * math.pi * freq * tt)
        ) * (env * amp)
        gl = math.sqrt(0.5 * (1.0 - pan))
        gr = math.sqrt(0.5 * (1.0 + pan))
        buf_l[i0:i1] += sig * gl
        buf_r[i0:i1] += sig * gr

    # Soft opening pad shimmer (D major / suspended, very quiet)
    for f, a, p in [(146.83, 0.028, -0.2), (220.00, 0.024, 0.2), (293.66, 0.018, 0.0), (369.99, 0.014, 0.15)]:
        add_tone(0.15, f, 3.8, a, pan=p, decay=0.85, h2=0.05, h3=0.0)

    # Subtle coin-flip chimes during stage setup
    add_tone(4.15, 523.25, 0.45, 0.06, pan=-0.35, decay=7.5)
    add_tone(4.35, 587.33, 0.45, 0.06, pan=+0.35, decay=7.5)

    # Pentatonic scale for gentle marimba step landings
    scale = [293.66, 329.63, 369.99, 440.00, 493.88, 587.33, 659.25]
    T = run.meet_time
    for k in range(1, T):
        t_land = tl.step_move_ends[k - 1]
        d_prev = run.dists[k - 1]
        d_cur = run.dists[k]
        if d_cur > d_prev:
            # Wrong-way symmetry break: soft warm minor-2nd tension drop
            add_tone(t_land - 0.04, 220.0, 0.70, 0.085, pan=-0.25, decay=4.0, h2=0.22)
            add_tone(t_land - 0.02, 207.65, 0.70, 0.075, pan=+0.25, decay=4.0, h2=0.18)
        elif d_cur < d_prev:
            # Closing back toward d=2: hopeful lift
            add_tone(t_land - 0.02, 440.0, 0.40, 0.065, pan=0.0, decay=7.0)
            add_tone(t_land + 0.03, 554.37, 0.40, 0.055, pan=0.1, decay=7.5)
        else:
            # Mirrored step: soft felt tick climbing subtly with position
            pos_mid = 0.5 * (run.path_a[k] + run.path_b[k])
            idx = int(round(pos_mid + 3)) % len(scale)
            f = scale[idx]
            amp = 0.048 if T > 12 else 0.062
            add_tone(t_land - 0.015, f, 0.24, amp, pan=-0.15 if k % 2 == 0 else 0.15, decay=13.0, h2=0.10, h3=0.02)

    # Triumphant warm major-9th harmonic chord on rendezvous!
    chord = [
        (293.66, 0.10, -0.25, 0.00),  # D4
        (369.99, 0.08, +0.20, 0.02),  # F#4
        (440.00, 0.08, -0.15, 0.04),  # A4
        (554.37, 0.06, +0.30, 0.07),  # C#5
        (659.25, 0.05,  0.00, 0.10),  # E5
        (880.00, 0.035, 0.10, 0.13),  # A5
    ]
    for f, a, p, off in chord:
        add_tone(tl.t_meet + off, f, 3.8, a, pan=p, decay=1.15, h2=0.12, h3=0.03)

    # Global soft fade-out at end
    fo0 = int(tl.t_fade_out * sr)
    if fo0 < n:
        fade = np.linspace(1.0, 0.0, n - fo0, dtype=np.float32)
        buf_l[fo0:] *= fade
        buf_r[fo0:] *= fade

    # Gentle soft-clip limiter
    stereo = np.stack([buf_l, buf_r], axis=-1)
    peak = float(np.max(np.abs(stereo)))
    if peak > 0.72:
        stereo *= 0.72 / peak
    pcm = (np.clip(stereo, -1.0, 1.0) * 32767.0).astype(np.int16)

    with wave.open(wav_path, "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(pcm.tobytes())


# ---------------------------------------------------------------------------
# Main 3Blue1Brown Frame Renderer (1920 x 1080)
# ---------------------------------------------------------------------------

class RendezvousRenderer:
    def __init__(
        self,
        run: RunResult,
        tl: Timeline,
        run_label: str,
        hist_scale: str = "auto",
        width: int = 1920,
        height: int = 1080,
    ) -> None:
        self.run = run
        self.tl = tl
        self.run_label = run_label
        self.W = width
        self.H = height
        if hist_scale == "auto":
            self.hist_scale = "log" if run.meet_time >= 12 else "linear"
        else:
            self.hist_scale = hist_scale

        self.fonts = FontPack()
        self.bg_base = make_vignette_bg(width, height)

        # Glow sprites (as uint8 RGBA numpy arrays for blazingly fast additive blit)
        self.glow_alice_lg = np.array(make_radial_glow(88, ALICE_RGB, power=2.4, peak=0.52))
        self.glow_alice_sm = np.array(make_radial_glow(34, ALICE_RGB, power=2.2, peak=0.72))
        self.glow_bob_lg = np.array(make_radial_glow(88, BOB_RGB, power=2.4, peak=0.52))
        self.glow_bob_sm = np.array(make_radial_glow(34, BOB_RGB, power=2.2, peak=0.72))
        self.glow_meet_xl = np.array(make_radial_glow(190, MEET_GOLD, power=2.6, peak=0.82))
        self.glow_meet_teal = np.array(make_radial_glow(135, MEET_TEAL, power=2.2, peak=0.65))
        self.glow_red = np.array(make_radial_glow(70, WARN_RED, power=2.3, peak=0.45))

        # Supersampled walker beacon icons
        self.walker_a = make_walker_sprite(ALICE_RGB, ALICE_CORE, scale=3)
        self.walker_b = make_walker_sprite(BOB_RGB, BOB_CORE, scale=3)

        # Layout coordinates (designed at 1920x1080)
        self.st_x0, self.st_y0 = 76, 372
        self.st_x1, self.st_y1 = 1236, 932
        self.plot_x0, self.plot_x1 = 162, 1188
        self.plot_y0, self.plot_y1 = 426, 876   # y0 = top (t = T_max), y1 = bottom (t = 0)

        self.line_y = 246  # 1D real line y (shares exact plot_x0..plot_x1 x-mapping!)

        self.card_dna = (1276, 372, 1848, 632)
        self.card_hist = (1276, 654, 1848, 932)

        # Integer x domain (symmetric-ish padding of 1 unit on each side)
        all_x = run.path_a + run.path_b
        self.xmin = min(all_x) - 1
        self.xmax = max(all_x) + 1
        # Keep comfortable minimum width of 6 units so short runs look balanced
        while self.xmax - self.xmin < 6:
            self.xmin -= 1
            self.xmax += 1

        # Space-time y domain [0, t_axis_max]
        T = run.meet_time
        if T <= 6:
            self.t_axis_max = float(max(T + 1, 6))
        elif T <= 12:
            self.t_axis_max = float(T + 1)
        else:
            self.t_axis_max = float(T + 2)

        # Deterministic golden spark particles for rendezvous burst
        prng = random.Random(run.seed * 997 + 17)
        self.sparks = []
        for i in range(28):
            ang = (2.0 * math.pi * i / 28.0) + prng.uniform(-0.10, 0.10)
            spd = prng.uniform(55.0, 210.0)
            rad = prng.uniform(2.0, 4.8)
            col = MEET_GOLD if i % 3 != 0 else (MEET_TEAL if i % 2 == 0 else (255, 255, 255))
            self.sparks.append((ang, spd, rad, col))

        # Pre-render crisp Computer Modern math textures
        self.tex_bounds_title = self.fonts.math_img(
            r"$4.2501056 \;\leq\; R_{\mathrm{dir}} \;\leq\; R^s \;\leq\; 4.2527536$",
            fontsize=15, color_hex="#E2E8F0", dpi=180
        )
        self.tex_mean_tag = self.fonts.math_img(
            rf"$\mathbb{{E}}[T] = {run.expected_time:.4f}$",
            fontsize=10, color_hex="#F7D354", dpi=165
        )
        self.tex_mean_small = self.fonts.math_img(
            rf"$\mathbb{{E}}[T]={run.expected_time:.2f}$",
            fontsize=9, color_hex="#F7D354", dpi=160
        )
        self.tex_dist_hdr = self.fonts.math_img(
            r"$|x_B - x_A|$", fontsize=9, color_hex="#94A3B8", dpi=155
        )
        self.tex_footer_eq = self.fonts.math_img(
            r"$4.250106 \leq R_{\mathrm{dir}} \leq R^s \leq 4.252754$",
            fontsize=9, color_hex="#94A3B8", dpi=150
        )
        self.tex_hist_title = self.fonts.math_img(
            r"$P(T = t)$", fontsize=11, color_hex="#EEF2F8", dpi=165
        )
        self.tex_setup_eq = self.fonts.math_img(
            r"$x_A(0)=-1,\quad x_B(0)=+1,\quad d_0 = 2$",
            fontsize=11, color_hex="#CBD5E1", dpi=165
        )

        # Build static pre-rendered card/panel frame layer? Fast enough to compose cleanly with fade-in.
        self._prepare_hist_bars()

    def _prepare_hist_bars(self) -> None:
        T = self.run.meet_time
        if self.hist_scale == "linear":
            self.hist_tmax = max(14, min(self.run.block_len, T + 6))
        else:
            self.hist_tmax = max(self.run.block_len, T + 1)

    def x_to_px(self, x: float) -> float:
        return self.plot_x0 + (x - self.xmin) / (self.xmax - self.xmin) * (self.plot_x1 - self.plot_x0)

    def t_to_py(self, t: float) -> float:
        return self.plot_y1 - (t / self.t_axis_max) * (self.plot_y1 - self.plot_y0)

    def interp_pos(self, path: List[int], sim_t: float) -> float:
        if sim_t <= 0.0:
            return float(path[0])
        T = len(path) - 1
        if sim_t >= T:
            return float(path[-1])
        k = int(math.floor(sim_t))
        frac = sim_t - k
        return path[k] * (1.0 - frac) + path[k + 1] * frac

    def active_caption(self, wall_t: float, sim_t: float, active_step: int, has_met: bool) -> Tuple[str, Tuple[int, int, int], float]:
        """Return (caption_text, rgb_color, alpha) for the 3b1b narrator strip."""
        run = self.run
        tl = self.tl
        T = run.meet_time
        d0 = run.draws[0]
        ori_txt = f"({'+1' if d0.dir_a > 0 else '−1'}, {'+1' if d0.dir_b > 0 else '−1'})"
        same_dir = (d0.dir_a == d0.dir_b)

        if wall_t < tl.t_title_fade:
            return "", TEXT_MAIN, 0.0
        if wall_t < 4.35:
            a = smooth((wall_t - tl.t_title_fade) / 0.45) * smooth((4.35 - wall_t) / 0.35)
            return "Two identical agents start at distance 2 — same algorithm, no communication.", TEXT_MAIN, a
        if wall_t < tl.t_setup_end:
            a = smooth((wall_t - 4.25) / 0.40) * smooth((tl.t_setup_end - wall_t) / 0.30)
            if same_dir:
                dir_word = "Right" if d0.dir_a > 0 else "Left"
                msg = f"Both independently flip {dir_word} {ori_txt} and draw a 27-step walk from 5,500 optimal blocks."
            elif d0.dir_a == -1 and d0.dir_b == 1:
                msg = f"Fair coin flips face them AWAY {ori_txt} — each independently draws a 27-step optimal walk."
            else:
                msg = f"Fair coin flips face them TOWARD each other {ori_txt} — they will meet on step 1!"
            return msg, TEXT_MAIN, a

        if has_met:
            dt = wall_t - tl.t_meet
            a = smooth(dt / 0.35)
            surv = survival_prob(run, T)
            if surv < 0.01:
                odds = int(round(1.0 / max(surv, 1e-12)))
                return f"Rendezvous at x = {run.meet_pos:+d}, t = {T}!   Only {surv*100:.3f}% of runs (~1 in {odds:,}) last this long.", MEET_GOLD, a
            return f"Rendezvous at x = {run.meet_pos:+d}, t = {T} — right near the optimal mean E[T] = {run.expected_time:.4f}!", MEET_GOLD, a

        k = max(1, min(active_step, T))
        d_prev = run.dists[k - 1]
        d_cur = run.dists[k]

        if k == T:
            return f"Step {k}: A moves {'right' if run.path_a[k] > run.path_a[k-1] else 'left'}, B moves {'left' if run.path_b[k] < run.path_b[k-1] else 'right'} — converging!", MEET_TEAL, 1.0

        if T <= 8:
            if same_dir and k <= d0.lcp:
                return f"Step {k}: Both independently play the same move — still trapped at distance d = 2.", TEXT_SUB, 1.0
            if d_cur > d_prev:
                return f"Step {k}: Symmetry breaks the wrong way — distance widens to d = {d_cur}!", WARN_RED, 1.0
            if d_cur < d_prev:
                return f"Step {k}: Closing the gap back down to d = {d_cur}.", MEET_TEAL, 1.0
            return f"Step {k}: Distance holds at d = {d_cur} as both explore the line.", TEXT_SUB, 1.0

        # Rich narrative captions for long unlucky runs
        if d_cur > d_prev:
            wrong_idx = sum(1 for j in range(1, k + 1) if run.dists[j] > run.dists[j - 1])
            if wrong_idx == 1:
                return f"Step {k}: Symmetry FINALLY breaks… the WRONG way!  Distance jumps to d = {d_cur}.", WARN_RED, 1.0
            return f"Step {k}: Another wrong-way divergence!  Pushed back out to d = {d_cur}.", WARN_RED, 1.0
        if d_cur > 2 and d_prev > 2:
            return f"Step {k}: Still marching in parallel at widened gap d = {d_cur}…", WARN_RED, 0.95
        if d_prev > 2 and d_cur == 2:
            return f"Step {k}: Pulling back together to d = 2 — one flip away from meeting.", MEET_TEAL, 1.0
        if k > d0.lcp and d_cur == 2:
            return f"Step {k}: Back in parallel at d = 2 — almost there…", TEXT_MAIN, 1.0
        if k <= 4:
            return f"Step {k}: Same coin flip {ori_txt} — independent walks happen to match (d = 2).", TEXT_SUB, 1.0
        if k in (5, 6):
            return f"Passing the average E[T] = {run.expected_time:.2f}… yet both still copy every single turn!", YELLOW_C, 1.0
        if k <= 11:
            return f"Step {k}: {k} identical moves in a row — chasing each other’s exact footprints (d = 2).", LOCK_PURPLE, 1.0
        if k <= 14:
            surv = survival_prob(run, k)
            return f"Step {k}: Still mirrored in lockstep!  Only {surv*100:.2f}% of runs survive this far.", LOCK_PURPLE, 1.0
        if k <= d0.lcp:
            surv = survival_prob(run, k)
            return f"Step {k}: {k} straight matching moves!  Survival drops to {surv*100:.3f}%.", (196, 154, 218), 1.0
        return f"Step {k}: Distance d = {d_cur}.", TEXT_SUB, 1.0

    # ------------------------------------------------------------------
    # Title Card (0 .. t_title_fade)
    # ------------------------------------------------------------------
    def render_title_card(self, wall_t: float) -> Image.Image:
        canvas = self.bg_base.copy()
        W, H = self.W, self.H

        # Subtle decorative converging worldlines drifting behind the title
        p = ease_out_cubic(clamp(wall_t / 2.2))
        y_mid = H * 0.50
        pts_a = [(140, y_mid + 210), (380, y_mid + 125), (560, y_mid + 175), (780, y_mid + 50), (960, y_mid)]
        pts_b = [(W - 140, y_mid - 210), (W - 380, y_mid - 125), (W - 560, y_mid - 175), (W - 780, y_mid - 50), (960, y_mid)]
        for pts, rgb in [(pts_a, ALICE_RGB), (pts_b, BOB_RGB)]:
            total_segs = len(pts) - 1
            prog = p * total_segs
            for i in range(total_segs):
                seg_u = clamp(prog - i)
                if seg_u <= 0:
                    break
                x1, y1 = pts[i]
                x2 = x1 + (pts[i + 1][0] - x1) * seg_u
                y2 = y1 + (pts[i + 1][1] - y1) * seg_u
                draw_glow_capsule(canvas, x1, y1, x2, y2, rgb, width=2.0, glow_radius=18.0, glow_strength=0.22, alpha=0.28)
        if p > 0.85:
            g_a = smooth((p - 0.85) / 0.15) * 0.25
            blend_sprite_add(canvas, self.glow_meet_teal, 960, y_mid, g_a)

        im = Image.fromarray(canvas, mode="RGB")
        draw = ImageDraw.Draw(im, "RGBA")

        a_title = smooth(wall_t / 0.70)
        dy_title = (1.0 - ease_out_cubic(clamp(wall_t / 0.75))) * 22.0
        a_sub = smooth((wall_t - 0.35) / 0.65)
        a_eq = smooth((wall_t - 0.70) / 0.65)
        a_badge = smooth((wall_t - 1.00) / 0.60)

        # Thin decorative gold/cyan gradient divider bar
        bar_w = int(680 * ease_out_cubic(clamp((wall_t - 0.25) / 0.75)))
        if bar_w > 4:
            bx0 = W // 2 - bar_w // 2
            bx1 = W // 2 + bar_w // 2
            draw.line([(bx0, 488), (W // 2, 488)], fill=(*ALICE_RGB, int(210 * a_sub)), width=2)
            draw.line([(W // 2, 488), (bx1, 488)], fill=(*BOB_RGB, int(210 * a_sub)), width=2)

        # Main Serif Title
        f_title = self.fonts.get("serif_b", 74)
        f_sub = self.fonts.get("serif_i", 36)
        f_sm = self.fonts.get("sans", 22)
        f_badge = self.fonts.get("sans_b", 23)

        draw.text((W // 2, 375 + dy_title), "Alpern’s Symmetric Rendezvous", font=f_title,
                  fill=(*TEXT_MAIN, int(255 * a_title)), anchor="mm")
        draw.text((W // 2, 444 + dy_title * 0.6), "on the Real Line", font=f_sub,
                  fill=(*ALICE_RGB, int(235 * a_sub)), anchor="mm")

        # Computer Modern certified interval equation
        eq_im = self.tex_bounds_title
        paste_rgba_alpha(im, eq_im, (W // 2 - eq_im.width // 2, 534), alpha=a_eq)

        draw.text((W // 2, 606),
                  f"Best Lean 4–Verified Strategy:  L = {self.run.block_len} renewal  ·  {self.run.num_blocks_in_support:,} optimal blocks  ·  17/4 = 4.25 disproved",
                  font=f_sm, fill=(*TEXT_SUB, int(220 * a_eq)), anchor="mm")

        # Run Badge Pill
        if a_badge > 0.01:
            is_long = self.run.meet_time >= 15
            pill_col = WARN_RED if is_long else MEET_TEAL
            pill_txt = f"{self.run_label}   ·   Random Seed = {self.run.seed}"
            bbox = draw.textbbox((0, 0), pill_txt, font=f_badge)
            pw = (bbox[2] - bbox[0]) + 64
            ph = 56
            px0, py0 = W // 2 - pw // 2, 678
            draw.rounded_rectangle(
                [px0, py0, px0 + pw, py0 + ph],
                radius=28,
                fill=(18, 25, 40, int(225 * a_badge)),
                outline=(*pill_col, int(220 * a_badge)),
                width=2,
            )
            draw.text((W // 2, py0 + ph // 2), pill_txt, font=f_badge,
                      fill=(*pill_col, int(255 * a_badge)), anchor="mm")

        return im

    # ------------------------------------------------------------------
    # Main Stage Frame
    # ------------------------------------------------------------------
    def render_stage(self, wall_t: float) -> Image.Image:
        run = self.run
        tl = self.tl
        T = run.meet_time
        W, H = self.W, self.H

        canvas = self.bg_base.copy()

        # Setup progress animations
        st_in = smooth((wall_t - tl.t_title_end) / 0.85)
        line_grow = ease_out_cubic(clamp((wall_t - 2.65) / 0.90))
        players_pop = ease_out_back(clamp((wall_t - 3.15) / 0.65))
        cards_in = smooth((wall_t - 3.40) / 0.75)
        coin_pop = smooth((wall_t - 4.10) / 0.55)

        sim_t, active_step, step_pulse, has_met = eval_sim_time(tl, wall_t)
        xa = self.interp_pos(run.path_a, sim_t)
        xb = self.interp_pos(run.path_b, sim_t)
        dist_now = abs(xb - xa)
        dist_int = int(round(dist_now))
        t_completed = int(math.floor(sim_t + 1e-6))

        # Which block are we displaying in the DNA card?
        cur_blk_idx = min(len(run.draws) - 1, max(0, (max(1, active_step) - 1) // run.block_len))
        draw_info = run.draws[cur_blk_idx]
        step_in_blk = active_step - cur_blk_idx * run.block_len if active_step > 0 else 0

        # --------------------------------------------------------------
        # Layer 1 (PIL RGB + RGBA true alpha-blending): Cards, grids, axes, translucent ribbon
        # --------------------------------------------------------------
        im = Image.fromarray(canvas, mode="RGB")
        dr = ImageDraw.Draw(im, "RGBA")

        # Subtle background vertical alignment guides (connecting 1D line to space-time x-axis)
        if st_in > 0.01:
            for xi in range(self.xmin, self.xmax + 1):
                px = self.x_to_px(xi)
                is_zero = (xi == 0)
                col = (54, 70, 98, int((92 if is_zero else 42) * st_in))
                dr.line([(px, self.line_y + 10), (px, self.plot_y0)], fill=col, width=1)

        # Space-time panel card
        if st_in > 0.01:
            dr.rounded_rectangle(
                [self.st_x0, self.st_y0, self.st_x1, self.st_y1],
                radius=18,
                fill=(*CARD_BG[:3], int(CARD_BG[3] * st_in)),
                outline=(*CARD_BORDER[:3], int(CARD_BORDER[3] * st_in)),
                width=2,
            )
            # Panel title
            dr.text((self.st_x0 + 26, self.st_y0 + 24), "Space–Time Worldlines",
                    font=self.fonts.get("serif_b", 23), fill=(*TEXT_MAIN, int(245 * st_in)), anchor="lm")
            dr.text((self.st_x0 + 278, self.st_y0 + 25), "x-axis aligned with live line above",
                    font=self.fonts.get("sans", 15), fill=(*TEXT_DIM, int(220 * st_in)), anchor="lm")

            # Legend top-right of space-time card
            lx = self.st_x1 - 310
            ly = self.st_y0 + 24
            for col_l, lbl, dx_off in [(ALICE_RGB, "Alice (A)", 0), (BOB_RGB, "Bob (B)", 112), (WARN_RED, "d = 4 split", 208)]:
                if lbl == "d = 4 split" and max(run.dists) <= 2:
                    continue
                dr.ellipse([lx + dx_off, ly - 5, lx + dx_off + 10, ly + 5], fill=(*col_l, int(240 * st_in)))
                dr.text((lx + dx_off + 16, ly), lbl, font=self.fonts.get("sans", 14),
                        fill=(*TEXT_SUB, int(230 * st_in)), anchor="lm")

            # Interior plot background
            dr.rectangle([self.plot_x0, self.plot_y0, self.plot_x1, self.plot_y1],
                         fill=(10, 14, 24, int(190 * st_in)))

            # Vertical x-gridlines
            for xi in range(self.xmin, self.xmax + 1):
                px = self.x_to_px(xi)
                is_zero = (xi == 0)
                gcol = (58, 74, 104, int(130 * st_in)) if is_zero else (30, 40, 60, int(115 * st_in))
                dr.line([(px, self.plot_y0), (px, self.plot_y1)], fill=gcol, width=2 if is_zero else 1)
                lbl = "0" if xi == 0 else f"{xi:+d}"
                dr.text((px, self.plot_y1 + 18), lbl, font=self.fonts.get("serif", 18),
                        fill=(*(TEXT_MAIN if is_zero else TEXT_SUB), int(230 * st_in)), anchor="mm")

            # Horizontal t-gridlines
            t_step = 1 if self.t_axis_max <= 8 else (2 if self.t_axis_max <= 16 else 4)
            ti = 0
            while ti <= int(self.t_axis_max):
                py = self.t_to_py(ti)
                dr.line([(self.plot_x0, py), (self.plot_x1, py)],
                        fill=(30, 40, 60, int(115 * st_in)), width=1)
                dr.text((self.plot_x0 - 16, py), str(ti), font=self.fonts.get("serif", 18),
                        fill=(*TEXT_SUB, int(225 * st_in)), anchor="rm")
                ti += t_step

            # Axis borders
            dr.line([(self.plot_x0, self.plot_y1), (self.plot_x1, self.plot_y1)],
                    fill=(*AXIS_COLOR, int(215 * st_in)), width=2)
            dr.line([(self.plot_x0, self.plot_y0), (self.plot_x0, self.plot_y1)],
                    fill=(*AXIS_COLOR, int(215 * st_in)), width=2)

            # Axis titles
            dr.text(((self.plot_x0 + self.plot_x1) / 2, self.plot_y1 + 42), "position  x",
                    font=self.fonts.get("serif_i", 20), fill=(*TEXT_SUB, int(220 * st_in)), anchor="mm")
            dr.text((self.st_x0 + 34, (self.plot_y0 + self.plot_y1) / 2), "t",
                    font=self.fonts.get("serif_i", 25), fill=(*TEXT_SUB, int(230 * st_in)), anchor="mm")

            # Horizontal gold dashed reference line at E[T] = 4.2528!
            py_mean = self.t_to_py(run.expected_time)
            if self.plot_y0 < py_mean < self.plot_y1:
                x_cur = self.plot_x0
                while x_cur < self.plot_x1:
                    dr.line([(x_cur, py_mean), (min(x_cur + 10, self.plot_x1), py_mean)],
                            fill=(*YELLOW_C, int(175 * st_in)), width=2)
                    x_cur += 18
                # Compact tag on right inside plot
                tm = self.tex_mean_tag
                tx = int(self.plot_x1 - tm.width - 12)
                ty = int(py_mean - tm.height - 6)
                dr.rounded_rectangle([tx - 7, ty - 4, tx + tm.width + 7, ty + tm.height + 4],
                                     radius=6, fill=(14, 18, 28, int(215 * st_in)),
                                     outline=(*YELLOW_C, int(140 * st_in)), width=1)
                paste_rgba_alpha(im, tm, (tx, ty), alpha=st_in)

            # Renewal boundary line at t = L if run spans > 1 block
            if T > run.block_len:
                for b in range(1, (T - 1) // run.block_len + 1):
                    py_b = self.t_to_py(b * run.block_len)
                    if self.plot_y0 < py_b < self.plot_y1:
                        dr.line([(self.plot_x0, py_b), (self.plot_x1, py_b)],
                                fill=(*MEET_TEAL, int(170 * st_in)), width=2)
                        dr.text((self.plot_x0 + 10, py_b - 12), f"Renewal Block {b + 1} (d = 2 preserved)",
                                font=self.fonts.get("sans_b", 13), fill=(*MEET_TEAL, int(210 * st_in)), anchor="lm")

            # Translucent distance ribbon between Alice & Bob worldlines!
            if sim_t > 0.0:
                full_k = int(math.floor(sim_t))
                for k in range(min(full_k + 1, T)):
                    u0 = float(k)
                    u1 = min(sim_t, float(k + 1))
                    if u1 <= u0:
                        break
                    frac = u1 - u0
                    ax0 = self.x_to_px(run.path_a[k])
                    bx0 = self.x_to_px(run.path_b[k])
                    ax1 = self.x_to_px(run.path_a[k] + (run.path_a[k + 1] - run.path_a[k]) * frac)
                    bx1 = self.x_to_px(run.path_b[k] + (run.path_b[k + 1] - run.path_b[k]) * frac)
                    y0 = self.t_to_py(u0)
                    y1 = self.t_to_py(u1)

                    d_seg = max(run.dists[k], run.dists[k + 1])
                    if run.dists[k + 1] == 0:
                        rcol = (*MEET_TEAL, 68)
                    elif d_seg >= 4:
                        rcol = (*WARN_RED, 76)
                    else:
                        rcol = (*LOCK_PURPLE, 56)
                    dr.polygon([(ax0, y0), (bx0, y0), (bx1, y1), (ax1, y1)], fill=rcol)

            # Subtle horizontal present-time scanline in plot
            if sim_t > 0.0 and not has_met:
                py_now = self.t_to_py(sim_t)
                dr.line([(self.plot_x0, py_now), (self.plot_x1, py_now)],
                        fill=(220, 232, 250, 56), width=1)

            # Vertical dotted tracking rays from 1D line down to worldline tips
            # (skipping across the Space-Time card header band so text stays pristine)
            if players_pop > 0.3:
                ray_a = clamp((players_pop - 0.3) / 0.7) * (0.52 if not has_met else 0.30)
                py_tip = self.t_to_py(sim_t)
                for px_val, rrgb in [(self.x_to_px(xa), ALICE_RGB), (self.x_to_px(xb), BOB_RGB)]:
                    for seg_y0, seg_y1 in [(self.line_y + 14, self.st_y0 - 4), (self.plot_y0 + 2, py_tip - 4)]:
                        yy_cur = seg_y0
                        while yy_cur < seg_y1:
                            dr.line([(px_val, yy_cur), (px_val, min(yy_cur + 5, seg_y1))],
                                    fill=(*rrgb, int(195 * ray_a)), width=2)
                            yy_cur += 12

        # --------------------------------------------------------------
        # Visited-ground highlight strips on the 1D number line
        # --------------------------------------------------------------
        if sim_t > 0.01:
            vis_a_min = min(run.path_a[:t_completed + 1] + [xa])
            vis_a_max = max(run.path_a[:t_completed + 1] + [xa])
            vis_b_min = min(run.path_b[:t_completed + 1] + [xb])
            vis_b_max = max(run.path_b[:t_completed + 1] + [xb])
            dr.rounded_rectangle(
                [self.x_to_px(vis_a_min), self.line_y - 9, self.x_to_px(vis_a_max), self.line_y - 3],
                radius=3, fill=(*ALICE_RGB, 92)
            )
            dr.rounded_rectangle(
                [self.x_to_px(vis_b_min), self.line_y + 3, self.x_to_px(vis_b_max), self.line_y + 9],
                radius=3, fill=(*BOB_RGB, 92)
            )

        # 1D Number Line axis & ticks
        if line_grow > 0.01:
            mid_x = (self.plot_x0 + self.plot_x1) * 0.5
            half_span = (self.plot_x1 - self.plot_x0) * 0.5 + 36
            lx0 = mid_x - half_span * line_grow
            lx1 = mid_x + half_span * line_grow
            dr.line([(lx0, self.line_y), (lx1, self.line_y)], fill=(176, 194, 222, 230), width=3)
            # Subtle end arrowheads
            if line_grow > 0.85:
                aa = int(220 * clamp((line_grow - 0.85) / 0.15))
                dr.polygon([(lx0 - 8, self.line_y), (lx0 + 6, self.line_y - 6), (lx0 + 6, self.line_y + 6)],
                           fill=(176, 194, 222, aa))
                dr.polygon([(lx1 + 8, self.line_y), (lx1 - 6, self.line_y - 6), (lx1 - 6, self.line_y + 6)],
                           fill=(176, 194, 222, aa))
            for xi in range(self.xmin, self.xmax + 1):
                px = self.x_to_px(xi)
                if lx0 + 8 <= px <= lx1 - 8:
                    is_zero = (xi == 0)
                    th = 13 if is_zero else 9
                    dr.line([(px, self.line_y - th), (px, self.line_y + th)],
                            fill=(*(TEXT_MAIN if is_zero else AXIS_COLOR), 235), width=3 if is_zero else 2)
                    lbl = "0" if is_zero else f"{xi:+d}"
                    dr.text((px, self.line_y + 28), lbl,
                            font=self.fonts.get("serif_b" if is_zero else "serif", 21 if is_zero else 19),
                            fill=(*(TEXT_MAIN if is_zero else TEXT_SUB), 240), anchor="mm")

            # Subtle hollow origin-start rings at x_A(0) = -1 and x_B(0) = +1
            if players_pop > 0.2:
                oa = int(175 * clamp(players_pop))
                for sx, scol, letter in [(-1, ALICE_RGB, "A"), (1, BOB_RGB, "B")]:
                    spx = self.x_to_px(sx)
                    dr.ellipse([spx - 7, self.line_y - 7, spx + 7, self.line_y + 7],
                               outline=(*scol, oa), width=2)
                    dr.text((spx - 3, self.line_y + 49), letter, font=self.fonts.get("serif_i", 14),
                            fill=(*scol, int(oa * 0.90)), anchor="mm")
                    dr.text((spx + 5, self.line_y + 53), "0", font=self.fonts.get("serif", 10),
                            fill=(*scol, int(oa * 0.90)), anchor="mm")

        # --------------------------------------------------------------
        # Dynamic Distance Bracket above the 1D walkers
        # --------------------------------------------------------------
        if players_pop > 0.45 and not has_met:
            ba = clamp((players_pop - 0.45) / 0.55)
            pxa = self.x_to_px(xa)
            pxb = self.x_to_px(xb)
            left_x, right_x = min(pxa, pxb), max(pxa, pxb)
            if right_x - left_x > 26:
                by = self.line_y - 112
                if dist_now > 2.35:
                    bcol = WARN_RED
                elif dist_now < 1.65:
                    bcol = MEET_TEAL
                else:
                    bcol = LOCK_PURPLE if (sim_t >= 2.0 and draw_info.dir_a == draw_info.dir_b) else (162, 180, 210)
                col_a = (*bcol, int(225 * ba))
                dr.line([(left_x, by + 10), (left_x, by), (right_x, by), (right_x, by + 10)], fill=col_a, width=2)
                d_label = f"d = {dist_int}" if abs(dist_now - dist_int) < 0.08 else f"d = {dist_now:.1f}"
                if dist_now > 3.5:
                    d_label += "  (wrong way!)"
                bf = self.fonts.get("sans_b", 16)
                bb = dr.textbbox((0, 0), d_label, font=bf)
                bw = (bb[2] - bb[0]) + 22
                mx = 0.5 * (left_x + right_x)
                dr.rounded_rectangle([mx - bw / 2, by - 14, mx + bw / 2, by + 12],
                                     radius=11, fill=(13, 18, 30, int(235 * ba)), outline=col_a, width=2)
                dr.text((mx, by - 1), d_label, font=bf, fill=(*bcol, int(255 * ba)), anchor="mm")

        # --------------------------------------------------------------
        # Right Panel Cards: Upper Rules/Summary Card + DNA Card + Histogram Card
        # --------------------------------------------------------------
        if cards_in > 0.01:
            outro_blend = smooth((wall_t - tl.t_outro_start) / 0.55) if (has_met and wall_t >= tl.t_outro_start) else 0.0
            if outro_blend < 0.995:
                self._draw_rules_card(im, dr, cards_in * (1.0 - outro_blend))
            if outro_blend > 0.005:
                self._draw_summary_overlay(im, dr, cards_in * outro_blend)
            self._draw_dna_card(im, dr, draw_info, step_in_blk, has_met, cards_in, coin_pop, cur_blk_idx)
            self._draw_hist_card(im, dr, sim_t, t_completed, has_met, cards_in)

        # --------------------------------------------------------------
        # Top Header Band & Live Telemetry Pills
        # --------------------------------------------------------------
        self._draw_header(im, dr, sim_t, dist_now, step_pulse, has_met, st_in)

        # --------------------------------------------------------------
        # Narrator Caption Strip (between 1D line and Space-Time panel)
        # --------------------------------------------------------------
        cap_txt, cap_col, cap_a = self.active_caption(wall_t, sim_t, active_step, has_met)
        if cap_txt and cap_a > 0.01:
            cf = self.fonts.get("serif_i", 24)
            cbb = dr.textbbox((0, 0), cap_txt, font=cf)
            cw = (cbb[2] - cbb[0]) + 44
            cx_cap = 0.5 * (self.st_x0 + self.st_x1)
            cy_cap = 335
            dr.rounded_rectangle([cx_cap - cw / 2, cy_cap - 21, cx_cap + cw / 2, cy_cap + 21],
                                 radius=16, fill=(14, 19, 32, int(205 * cap_a)),
                                 outline=(*cap_col, int(95 * cap_a)), width=1)
            dr.text((cx_cap, cy_cap), cap_txt, font=cf, fill=(*cap_col, int(250 * cap_a)), anchor="mm")

        # --------------------------------------------------------------
        # Bottom Progress Bar & Citation Footer
        # --------------------------------------------------------------
        self._draw_footer(im, dr, sim_t, has_met, st_in)

        # --------------------------------------------------------------
        # Layer 2 (NumPy SDF): Razor-Sharp Glowing Neon Worldlines & Halos
        # --------------------------------------------------------------
        rgb_buf = np.array(im.convert("RGB"), dtype=np.uint8)

        if st_in > 0.01 and sim_t > 0.0:
            full_k = int(math.floor(sim_t))
            # Draw Alice & Bob worldlines
            for path, p_rgb, p_core in [(run.path_a, ALICE_RGB, ALICE_CORE), (run.path_b, BOB_RGB, BOB_CORE)]:
                for k in range(min(full_k + 1, T)):
                    u0 = float(k)
                    u1 = min(sim_t, float(k + 1))
                    if u1 <= u0:
                        break
                    frac = u1 - u0
                    sx1 = self.x_to_px(path[k])
                    sy1 = self.t_to_py(u0)
                    sx2 = self.x_to_px(path[k] + (path[k + 1] - path[k]) * frac)
                    sy2 = self.t_to_py(u1)
                    lw = 3.6 if T <= 10 else 3.0
                    draw_glow_capsule(rgb_buf, sx1, sy1, sx2, sy2, p_rgb, core_rgb=p_core,
                                      width=lw, glow_radius=12.0, glow_strength=0.40, alpha=st_in)

            # Small luminous integer nodes along traced worldlines
            node_r = 4.6 if T <= 10 else 3.5
            for k in range(0, min(t_completed + 1, T)):
                py_k = self.t_to_py(k)
                draw_aa_circle(rgb_buf, self.x_to_px(run.path_a[k]), py_k, node_r, ALICE_CORE, alpha=0.88 * st_in)
                draw_aa_circle(rgb_buf, self.x_to_px(run.path_b[k]), py_k, node_r, BOB_CORE, alpha=0.88 * st_in)
                # Subtle coral flare on wrong-way divergence vertices
                if k >= 1 and run.dists[k] > run.dists[k - 1]:
                    draw_aa_circle(rgb_buf, self.x_to_px(run.path_a[k]), py_k, node_r + 5.0, WARN_RED, alpha=0.72, ring_width=2.0)
                    draw_aa_circle(rgb_buf, self.x_to_px(run.path_b[k]), py_k, node_r + 5.0, WARN_RED, alpha=0.72, ring_width=2.0)

        # Worldline active moving tips
        if players_pop > 0.1:
            tip_a = clamp(players_pop)
            py_now = self.t_to_py(sim_t)
            pxa = self.x_to_px(xa)
            pxb = self.x_to_px(xb)
            if not has_met:
                blend_sprite_add(rgb_buf, self.glow_alice_sm, pxa, py_now, 0.78 * tip_a)
                blend_sprite_add(rgb_buf, self.glow_bob_sm, pxb, py_now, 0.78 * tip_a)
                draw_aa_circle(rgb_buf, pxa, py_now, 6.2, ALICE_RGB, alpha=tip_a)
                draw_aa_circle(rgb_buf, pxa, py_now, 3.0, ALICE_CORE, alpha=tip_a)
                draw_aa_circle(rgb_buf, pxb, py_now, 6.2, BOB_RGB, alpha=tip_a)
                draw_aa_circle(rgb_buf, pxb, py_now, 3.0, BOB_CORE, alpha=tip_a)

            # Soft glowing radial pools behind the 1D line walkers
            if dist_now > 3.5 and not has_met:
                blend_sprite_add(rgb_buf, self.glow_red, 0.5 * (pxa + pxb), self.line_y - 36, 0.25)
            blend_sprite_add(rgb_buf, self.glow_alice_lg, pxa, self.line_y - 38, 0.65 * tip_a)
            blend_sprite_add(rgb_buf, self.glow_bob_lg, pxb, self.line_y - 38, 0.65 * tip_a)
            # Crisp dot on number line directly under feet
            draw_aa_circle(rgb_buf, pxa, self.line_y, 6.5 * tip_a, ALICE_RGB, alpha=0.95)
            draw_aa_circle(rgb_buf, pxa, self.line_y, 3.0 * tip_a, ALICE_CORE, alpha=0.95)
            draw_aa_circle(rgb_buf, pxb, self.line_y, 6.5 * tip_a, BOB_RGB, alpha=0.95)
            draw_aa_circle(rgb_buf, pxb, self.line_y, 3.0 * tip_a, BOB_CORE, alpha=0.95)

        # Rendezvous starburst, expanding shockwaves & sparkles!
        if has_met:
            dt = wall_t - tl.t_meet
            mpx = self.x_to_px(run.meet_pos)
            mpy_line = self.line_y - 36
            mpy_plot = self.t_to_py(T)

            flash = math.exp(-dt * 2.2)
            sustain = 0.42 + 0.12 * math.sin(dt * 3.8)
            blend_sprite_add(rgb_buf, self.glow_meet_xl, mpx, mpy_line, 0.45 + 0.70 * flash)
            blend_sprite_add(rgb_buf, self.glow_meet_teal, mpx, mpy_line, sustain)
            blend_sprite_add(rgb_buf, self.glow_meet_teal, mpx, mpy_plot, 0.55 + 0.50 * flash)

            # Expanding shockwave rings on both the 1D line and space-time intersection!
            for r_off, r_col, max_r in [(0.0, MEET_GOLD, 165.0), (0.18, MEET_TEAL, 145.0), (0.42, (255, 255, 255), 115.0)]:
                u = (dt - r_off) / 1.35
                if 0.0 < u < 1.0:
                    rad = 10.0 + ease_out_cubic(u) * max_r
                    ra = (1.0 - u) ** 1.6 * 0.92
                    draw_aa_circle(rgb_buf, mpx, mpy_line, rad, r_col, alpha=ra, ring_width=3.2 * (1.0 - 0.5 * u), additive=True)
                    draw_aa_circle(rgb_buf, mpx, mpy_plot, rad * 0.58, r_col, alpha=ra * 0.9, ring_width=2.6 * (1.0 - 0.5 * u), additive=True)

            # Radiant sparkles flying outward around the 1D meeting point
            if dt < 2.2:
                su = dt / 2.2
                drag = ease_out_cubic(clamp(dt / 1.15))
                sa = (1.0 - su) ** 1.7
                for ang, spd, srad, scol in self.sparks:
                    sx = mpx + math.cos(ang) * spd * drag
                    sy = mpy_line + math.sin(ang) * spd * 0.62 * drag
                    draw_aa_circle(rgb_buf, sx, sy, srad * (1.0 - 0.45 * su), scol, alpha=sa, additive=True)

            # Glowing gold-teal meeting point marker on space-time diagram
            draw_aa_circle(rgb_buf, mpx, mpy_plot, 11.0, MEET_TEAL, alpha=0.95)
            draw_aa_circle(rgb_buf, mpx, mpy_plot, 6.5, MEET_GOLD, alpha=1.0)
            draw_aa_circle(rgb_buf, mpx, mpy_plot, 3.0, (255, 255, 255), alpha=1.0)

        # --------------------------------------------------------------
        # Layer 3 (PIL RGB + RGBA true alpha-blending): Stylized Walkers, Chevrons, Meet Tag
        # --------------------------------------------------------------
        final_im = Image.fromarray(rgb_buf, mode="RGB")
        fdr = ImageDraw.Draw(final_im, "RGBA")

        if players_pop > 0.02:
            sc = max(0.05, players_pop * 0.80)
            pxa = self.x_to_px(xa)
            pxb = self.x_to_px(xb)
            # When they meet, offset icons by +-14 px side-by-side so both are warmly visible together!
            if has_met:
                sep = 17.0 * smooth((wall_t - tl.t_meet) / 0.35)
                draw_xa, draw_xb = pxa - sep, pxb + sep
            else:
                draw_xa, draw_xb = pxa, pxb

            for wx, sprite, lbl, col, path_ref, init_dir in [
                (draw_xa, self.walker_a, "A", ALICE_RGB, run.path_a, draw_info.dir_a),
                (draw_xb, self.walker_b, "B", BOB_RGB, run.path_b, draw_info.dir_b),
            ]:
                nw = max(4, int(round(sprite.width * sc)))
                nh = max(4, int(round(sprite.height * sc)))
                sp_s = sprite.resize((nw, nh), Image.Resampling.LANCZOS) if abs(sc - 1.0) > 0.01 else sprite
                bob_y = 0.0
                if not has_met and sim_t > 0.0 and active_step > 0:
                    # Subtle bouncy walking stride while gliding between integers
                    frac = sim_t - math.floor(sim_t)
                    bob_y = -4.0 * math.sin(math.pi * frac)
                elif has_met:
                    dt = wall_t - tl.t_meet
                    bob_y = -8.0 * math.exp(-dt * 3.5) * abs(math.sin(dt * 9.0))
                paste_rgba_alpha(final_im, sp_s, (int(round(wx - nw / 2)), int(round(self.line_y - nh - 5 + bob_y))))

                # Crisp label badge inside/above
                fdr.text((wx, self.line_y - nh - 16 + bob_y), lbl,
                         font=self.fonts.get("serif_b", 21), fill=(*col, 255), anchor="mm")

                # Live directional velocity chevron during coin-flip & walk
                if not has_met and coin_pop > 0.1:
                    if active_step > 0 and active_step <= T:
                        cur_dir = 1 if path_ref[active_step] > path_ref[active_step - 1] else -1
                    else:
                        cur_dir = init_dir
                    cx_arr = wx + cur_dir * (nw * 0.5 + 11)
                    cy_arr = self.line_y - nh * 0.52 + bob_y
                    ca = int(230 * coin_pop)
                    if cur_dir > 0:
                        fdr.polygon([(cx_arr + 9, cy_arr), (cx_arr - 4, cy_arr - 7), (cx_arr - 4, cy_arr + 7)],
                                    fill=(*col, ca))
                    else:
                        fdr.polygon([(cx_arr - 9, cy_arr), (cx_arr + 4, cy_arr - 7), (cx_arr + 4, cy_arr + 7)],
                                    fill=(*col, ca))

        # Meeting point callout tag on space-time diagram
        if has_met:
            dt = wall_t - tl.t_meet
            ta = smooth(dt / 0.45)
            mpx = self.x_to_px(run.meet_pos)
            mpy = self.t_to_py(T)
            tag_txt = f"Meet ({run.meet_pos:+d}, t={T})"
            tf = self.fonts.get("sans_b", 16)
            tbb = fdr.textbbox((0, 0), tag_txt, font=tf)
            tw = (tbb[2] - tbb[0]) + 22
            # Place right or left inside plot so it never clips
            tx = mpx + 18 if (mpx + 18 + tw < self.plot_x1 - 8) else (mpx - 18 - tw)
            ty = max(self.plot_y0 + 10, mpy - 16)
            fdr.rounded_rectangle([tx, ty, tx + tw, ty + 30], radius=9,
                                  fill=(14, 24, 30, int(235 * ta)),
                                  outline=(*MEET_GOLD, int(235 * ta)), width=2)
            fdr.text((tx + tw / 2, ty + 15), tag_txt, font=tf, fill=(*MEET_GOLD, int(255 * ta)), anchor="mm")

        return final_im

    def _draw_header(
        self, im: Image.Image, dr: ImageDraw.ImageDraw,
        sim_t: float, dist_now: float, step_pulse: float, has_met: bool, alpha: float
    ) -> None:
        if alpha <= 0.01:
            return
        run = self.run
        a = int(255 * alpha)

        # Left Title + Subtitle
        dr.text((76, 42), "Alpern’s Symmetric Rendezvous", font=self.fonts.get("serif_b", 35),
                fill=(*TEXT_MAIN, a), anchor="lm")
        is_long = run.meet_time >= 15
        badge_col = WARN_RED if is_long else MEET_TEAL
        sub_l = f"Optimal L = {run.block_len} Strategy   ·   "
        dr.text((78, 79), sub_l, font=self.fonts.get("sans", 18), fill=(*TEXT_SUB, int(225 * alpha)), anchor="lm")
        w_sub = dr.textlength(sub_l, font=self.fonts.get("sans", 18))
        dr.text((78 + w_sub, 79), f"{self.run_label}  (seed = {run.seed})",
                font=self.fonts.get("sans_b", 18), fill=(*badge_col, a), anchor="lm")

        # Subtle header underline
        dr.line([(76, 104), (1848, 104)], fill=(45, 58, 86, int(150 * alpha)), width=1)

        # Right Telemetry Pill 1: Time t
        p1 = (1390, 22, 1598, 90)
        border_t = MEET_GOLD if has_met else (tuple(int(c + (255 - c) * 0.25 * step_pulse) for c in ALICE_RGB))
        dr.rounded_rectangle(p1, radius=14, fill=(16, 22, 36, int(235 * alpha)),
                             outline=(*border_t, int(185 * alpha)), width=2)
        dr.text((1412, 40), "STEP  t", font=self.fonts.get("sans_b", 12), fill=(*TEXT_DIM, a), anchor="lm")
        t_disp = f"{run.meet_time}" if has_met else f"{sim_t:.1f}"
        dr.text((1494, 64), f"t = {t_disp}", font=self.fonts.get("mono_b", 26),
                fill=(*(MEET_GOLD if has_met else TEXT_MAIN), a), anchor="mm")

        # Right Telemetry Pill 2: Distance d = |x_B - x_A|
        p2 = (1620, 22, 1848, 90)
        if has_met:
            dcol, dtxt = MEET_TEAL, "d = 0  MET!"
        elif dist_now > 2.35:
            dcol, dtxt = WARN_RED, f"d = {dist_now:.1f}" if abs(dist_now - round(dist_now)) > 0.08 else f"d = {int(round(dist_now))}"
        else:
            dcol = LOCK_PURPLE if (sim_t >= 2.0 and run.draws[0].dir_a == run.draws[0].dir_b) else TEXT_MAIN
            dtxt = f"d = {dist_now:.1f}" if abs(dist_now - round(dist_now)) > 0.08 else f"d = {int(round(dist_now))}"
        dr.rounded_rectangle(p2, radius=14, fill=(16, 22, 36, int(235 * alpha)),
                             outline=(*dcol, int(205 * alpha)), width=2)
        dr.text((1640, 40), "DISTANCE", font=self.fonts.get("sans_b", 12), fill=(*TEXT_DIM, a), anchor="lm")
        paste_rgba_alpha(im, self.tex_dist_hdr, (1724, 31), alpha=alpha * 0.85)
        dr.text((1734, 65), dtxt, font=self.fonts.get("mono_b", 25), fill=(*dcol, a), anchor="mm")

    def _draw_dna_card(
        self, im: Image.Image, dr: ImageDraw.ImageDraw,
        info: BlockDraw, step_in_blk: int, has_met: bool,
        alpha: float, coin_pop: float, blk_idx: int
    ) -> None:
        x0, y0, x1, y1 = self.card_dna
        a = int(255 * alpha)
        dr.rounded_rectangle([x0, y0, x1, y1], radius=18,
                             fill=(*CARD_BG[:3], int(CARD_BG[3] * alpha)),
                             outline=(*CARD_BORDER[:3], int(CARD_BORDER[3] * alpha)), width=2)
        title = "Drawn Strategy Blocks" if blk_idx == 0 else f"Renewal Block #{blk_idx + 1}"
        dr.text((x0 + 24, y0 + 26), title, font=self.fonts.get("serif_b", 22), fill=(*TEXT_MAIN, a), anchor="lm")
        dr.text((x1 - 22, y0 + 27), f"i.i.d. from {self.run.num_blocks_in_support:,} words",
                font=self.fonts.get("sans", 14), fill=(*TEXT_DIM, a), anchor="rm")

        # Two coin-flip & block metadata rows
        ca = alpha * max(0.15, coin_pop)
        for row_y, name, col, d_val, b_idx, prob in [
            (y0 + 70, "Alice (A)", ALICE_RGB, info.dir_a, info.idx_a, info.prob_a),
            (y0 + 108, "Bob   (B)", BOB_RGB, info.dir_b, info.idx_b, info.prob_b),
        ]:
            dr.ellipse([x0 + 24, row_y - 6, x0 + 36, row_y + 6], fill=(*col, int(245 * ca)))
            dr.text((x0 + 46, row_y), name, font=self.fonts.get("mono_b", 16), fill=(*col, int(250 * ca)), anchor="lm")
            dir_lbl = "δ = +1  →" if d_val > 0 else "δ = −1  ←"
            dr.rounded_rectangle([x0 + 160, row_y - 13, x0 + 266, row_y + 13], radius=8,
                                 fill=(24, 33, 52, int(235 * ca)), outline=(*col, int(170 * ca)), width=1)
            dr.text((x0 + 213, row_y), dir_lbl, font=self.fonts.get("sans_b", 14), fill=(*TEXT_MAIN, int(245 * ca)), anchor="mm")
            dr.text((x0 + 282, row_y), f"Block #{b_idx:,}   (p = {prob*100:.4f}%)",
                    font=self.fonts.get("sans", 14), fill=(*TEXT_SUB, int(225 * ca)), anchor="lm")

        # 27-step visual DNA ribbon (world-frame move signs? Show local block word + / -!)
        L = self.run.block_len
        rib_x0 = x0 + 50
        rib_w = (x1 - 24) - rib_x0
        cell_w = rib_w / L
        cell_h = 26
        ya = y0 + 148
        yb = y0 + 190

        dr.text((x0 + 24, ya + cell_h / 2), "A", font=self.fonts.get("serif_b", 18), fill=(*ALICE_RGB, a), anchor="lm")
        dr.text((x0 + 24, yb + cell_h / 2), "B", font=self.fonts.get("serif_b", 18), fill=(*BOB_RGB, a), anchor="lm")

        same_ori = (info.dir_a == info.dir_b)
        for j in range(L):
            cx0 = rib_x0 + j * cell_w + 1.0
            cx1 = rib_x0 + (j + 1) * cell_w - 1.0
            cxm = 0.5 * (cx0 + cx1)
            step_num = j + 1
            global_step = blk_idx * L + step_num
            ch_a = info.word_a[j]
            ch_b = info.word_b[j]
            wa_world = info.dir_a * (1 if ch_a == "+" else -1)
            wb_world = info.dir_b * (1 if ch_b == "+" else -1)
            same_move = (wa_world == wb_world)
            revealed = (step_num <= step_in_blk)
            is_cur = (step_num == step_in_blk)
            is_meet_cell = (has_met and global_step == self.run.meet_time)

            if revealed:
                if is_meet_cell:
                    fa = (*MEET_TEAL, int(235 * alpha))
                    fb = (*MEET_TEAL, int(235 * alpha))
                    tc = (10, 16, 24, a)
                else:
                    fa = (*ALICE_RGB, int((200 if ch_a == "+" else 115) * alpha))
                    fb = (*BOB_RGB, int((200 if ch_b == "+" else 115) * alpha))
                    tc = (10, 14, 22, a) if is_cur else (*TEXT_MAIN, a)
            else:
                fa = (24, 32, 49, int(195 * alpha))
                fb = (24, 32, 49, int(195 * alpha))
                tc = (92, 108, 134, int(135 * alpha))

            out_a = (*MEET_GOLD, a) if (is_cur or is_meet_cell) else (48, 62, 88, int(180 * alpha))
            out_b = (*MEET_GOLD, a) if (is_cur or is_meet_cell) else (48, 62, 88, int(180 * alpha))
            dr.rounded_rectangle([cx0, ya, cx1, ya + cell_h], radius=3, fill=fa, outline=out_a, width=2 if is_cur else 1)
            dr.rounded_rectangle([cx0, yb, cx1, yb + cell_h], radius=3, fill=fb, outline=out_b, width=2 if is_cur else 1)

            sf = self.fonts.get("mono_b", 13)
            # Show world move arrows/signs (+ right, - left) for intuitive reading!
            sa_txt = "+" if wa_world > 0 else "−"
            sb_txt = "+" if wb_world > 0 else "−"
            dr.text((cxm, ya + cell_h / 2), sa_txt, font=sf, fill=tc, anchor="mm")
            dr.text((cxm, yb + cell_h / 2), sb_txt, font=sf, fill=tc, anchor="mm")

            # Tiny step match/mismatch dot between rows A and B
            my = 0.5 * (ya + cell_h + yb)
            if revealed:
                if is_meet_cell:
                    dr.ellipse([cxm - 4, my - 4, cxm + 4, my + 4], fill=(*MEET_GOLD, a))
                elif same_move:
                    dr.ellipse([cxm - 2.3, my - 2.3, cxm + 2.3, my + 2.3], fill=(*LOCK_PURPLE, int(225 * alpha)))
                else:
                    is_wider = (global_step < len(self.run.dists) and self.run.dists[global_step] > self.run.dists[global_step - 1])
                    d_dot = WARN_RED if is_wider else MEET_TEAL
                    dr.line([(cxm - 3, my - 3), (cxm + 3, my + 3)], fill=(*d_dot, a), width=2)
                    dr.line([(cxm - 3, my + 3), (cxm + 3, my - 3)], fill=(*d_dot, a), width=2)

            # Faint step ticks every 5 steps
            if step_num in (1, 5, 10, 15, 20, 25, L):
                dr.text((cxm, ya - 9), str(step_num), font=self.fonts.get("sans", 10),
                        fill=(*TEXT_DIM, int(185 * alpha)), anchor="mm")

        # Bottom summary footer inside DNA card (concise so left & right never collide)
        matched_shown = min(step_in_blk, info.lcp) if same_ori else 0
        if same_ori and matched_shown >= 1:
            lcp_txt = f"Prefix match: {matched_shown} move{'s' if matched_shown != 1 else ''}"
            if step_in_blk > info.lcp:
                lcp_txt = f"Prefix match: {info.lcp}  ·  split at t = {info.lcp + 1}"
            lcp_col = LOCK_PURPLE if matched_shown >= 6 else TEXT_SUB
        else:
            lcp_txt = "World steps: + right, − left"
            lcp_col = TEXT_SUB
        dr.text((x0 + 24, y1 - 21), lcp_txt, font=self.fonts.get("sans_b", 13), fill=(*lcp_col, a), anchor="lm")
        dr.text((x1 - 22, y1 - 21), "net Δx = ±1 (renewal)",
                font=self.fonts.get("sans", 12), fill=(*TEXT_DIM, a), anchor="rm")

    def _draw_hist_card(
        self, im: Image.Image, dr: ImageDraw.ImageDraw,
        sim_t: float, t_completed: int, has_met: bool, alpha: float
    ) -> None:
        run = self.run
        x0, y0, x1, y1 = self.card_hist
        a = int(255 * alpha)
        dr.rounded_rectangle([x0, y0, x1, y1], radius=18,
                             fill=(*CARD_BG[:3], int(CARD_BG[3] * alpha)),
                             outline=(*CARD_BORDER[:3], int(CARD_BORDER[3] * alpha)), width=2)

        dr.text((x0 + 24, y0 + 25), "Meeting-Time Law", font=self.fonts.get("serif_b", 22), fill=(*TEXT_MAIN, a), anchor="lm")
        paste_rgba_alpha(im, self.tex_hist_title, (x0 + 214, y0 + 13), alpha=alpha)
        scale_tag = "log scale · exact" if (self.hist_scale == "log" and run.pmf_is_exact) else (
            "linear · exact" if run.pmf_is_exact else f"{self.hist_scale} · MC"
        )
        dr.text((x1 - 22, y0 + 26), scale_tag, font=self.fonts.get("sans", 13), fill=(*TEXT_DIM, a), anchor="rm")

        # Live survival probability callout row
        t_query = run.meet_time if has_met else max(1, t_completed + (1 if sim_t > t_completed + 0.05 else 0))
        surv = survival_prob(run, t_query)
        if surv >= 0.10:
            s_pct = f"{surv * 100:.1f}%"
        elif surv >= 0.01:
            s_pct = f"{surv * 100:.2f}%"
        else:
            s_pct = f"{surv * 100:.3f}%"
        odds_str = f"  (~1 in {int(round(1.0 / surv)):,})" if surv < 0.05 else ""
        s_col = MEET_GOLD if has_met else (WARN_RED if surv < 0.005 else (LOCK_PURPLE if surv < 0.05 else ALICE_RGB))
        lbl_pre = f"Final tail  P(T ≥ {run.meet_time}) = " if has_met else f"Survival  P(T ≥ {t_query}) = "
        dr.text((x0 + 24, y0 + 57), lbl_pre, font=self.fonts.get("sans", 15), fill=(*TEXT_SUB, a), anchor="lm")
        lw = dr.textlength(lbl_pre, font=self.fonts.get("sans", 15))
        dr.text((x0 + 24 + lw, y0 + 57), s_pct + odds_str, font=self.fonts.get("mono_b", 15), fill=(*s_col, a), anchor="lm")

        # Histogram plot area
        hx0, hy0 = x0 + 62, y0 + 82
        hx1, hy1 = x1 - 22, y1 - 36
        dr.rectangle([hx0, hy0, hx1, hy1], fill=(10, 14, 24, int(190 * alpha)))

        tmax = self.hist_tmax
        log_min, log_max = -4.55, -0.42  # 0.0028% to 38%

        def p_to_y(p: float) -> float:
            if self.hist_scale == "log":
                if p <= 0:
                    return hy1
                lv = math.log10(max(p, 10 ** log_min))
                u = clamp((lv - log_min) / (log_max - log_min))
                return hy1 - u * (hy1 - hy0)
            else:
                u = clamp(p / 0.28)
                return hy1 - u * (hy1 - hy0)

        # Horizontal y-grid ticks
        if self.hist_scale == "log":
            ticks = [(0.25, "25%"), (0.10, "10%"), (0.01, "1%"), (0.001, "0.1%"), (0.0001, "0.01%")]
        else:
            ticks = [(0.25, "25%"), (0.20, "20%"), (0.15, "15%"), (0.10, "10%"), (0.05, "5%"), (0.0, "0%")]
        for tv, tlbl in ticks:
            ty = p_to_y(tv)
            dr.line([(hx0, ty), (hx1, ty)], fill=(30, 40, 60, int(120 * alpha)), width=1)
            dr.text((hx0 - 7, ty), tlbl, font=self.fonts.get("sans", 11), fill=(*TEXT_DIM, a), anchor="rm")

        # Bars for t = 1..tmax
        bar_step = (hx1 - hx0) / tmax
        gap = max(1.2, bar_step * 0.16)
        for ti in range(1, tmax + 1):
            p = point_prob(run, ti)
            bx0 = hx0 + (ti - 1) * bar_step + gap * 0.5
            bx1 = hx0 + ti * bar_step - gap * 0.5
            by = p_to_y(p)
            if has_met and ti == run.meet_time:
                bcol = (*MEET_GOLD, int(248 * alpha))
                bout = (255, 255, 255, a)
            elif ti <= t_completed and not has_met:
                # Elapsed opportunity
                bcol = (52, 65, 92, int(165 * alpha))
                bout = None
            elif not has_met and ti == t_completed + 1 and sim_t > 0.0:
                bcol = (*ALICE_RGB, int(235 * alpha))
                bout = (*ALICE_CORE, a)
            else:
                bcol = (74, 152, 186, int(185 * alpha)) if not has_met else (56, 78, 108, int(155 * alpha))
                bout = None

            if p > 0 and hy1 - by >= 1.0:
                dr.rectangle([bx0, by, bx1, hy1], fill=bcol, outline=bout, width=1 if bout else 0)

            # X tick labels (avoid crowding immediate neighbors of highlighted meet_time)
            show_lbl = (ti in (1, 4, 7, 10, 14) if tmax <= 15 else ti in (1, 5, 10, 15, 20, 25, tmax))
            if has_met and ti != run.meet_time and abs(ti - run.meet_time) == 1:
                show_lbl = False
            if show_lbl or (has_met and ti == run.meet_time):
                lcol = MEET_GOLD if (has_met and ti == run.meet_time) else TEXT_DIM
                dr.text((0.5 * (bx0 + bx1), hy1 + 12), str(ti), font=self.fonts.get("sans_b" if (has_met and ti == run.meet_time) else "sans", 11),
                        fill=(*lcol, a), anchor="mm")

        # Vertical gold dashed line at E[T] = 4.2528
        ex = hx0 + (run.expected_time - 0.5) * bar_step
        if hx0 <= ex <= hx1:
            yy_c = hy0
            while yy_c < hy1:
                dr.line([(ex, yy_c), (ex, min(yy_c + 6, hy1))], fill=(*YELLOW_C, int(205 * alpha)), width=2)
                yy_c += 10
            paste_rgba_alpha(im, self.tex_mean_small, (int(ex + 5), int(hy0 + 4)), alpha=alpha)

        # Live cursor arrow marking current sim_t
        if sim_t > 0.0:
            cx_t = hx0 + (clamp(sim_t, 0.5, tmax) - 0.5) * bar_step
            ccol = MEET_GOLD if has_met else (255, 255, 255)
            dr.line([(cx_t, hy0), (cx_t, hy1)], fill=(*ccol, int(165 * alpha)), width=2)
            dr.polygon([(cx_t, hy0 + 7), (cx_t - 5, hy0 - 2), (cx_t + 5, hy0 - 2)], fill=(*ccol, a))

        # Axes border
        dr.line([(hx0, hy1), (hx1, hy1)], fill=(*AXIS_COLOR, int(200 * alpha)), width=2)
        dr.line([(hx0, hy0), (hx0, hy1)], fill=(*AXIS_COLOR, int(200 * alpha)), width=2)
        dr.text((0.5 * (hx0 + hx1), y1 - 11), "meeting step  t", font=self.fonts.get("serif_i", 14),
                fill=(*TEXT_DIM, a), anchor="mm")

    def _draw_rules_card(self, im: Image.Image, dr: ImageDraw.ImageDraw, alpha: float) -> None:
        """Sleek upper-right rule/bounds card above the DNA panel (morphs into Summary on meet)."""
        if alpha <= 0.01:
            return
        bx0, by0, bx1, by1 = 1276, 148, 1848, 344
        a = int(255 * alpha)
        dr.rounded_rectangle([bx0, by0, bx1, by1], radius=18,
                             fill=(*CARD_BG[:3], int(218 * alpha)),
                             outline=(*CARD_BORDER[:3], int(205 * alpha)), width=2)
        dr.text((bx0 + 24, by0 + 27), "Problem Rules", font=self.fonts.get("serif_b", 22),
                fill=(*TEXT_MAIN, a), anchor="lm")
        dr.text((bx1 - 22, by0 + 28), "symmetric · zero comms", font=self.fonts.get("sans", 13),
                fill=(*TEXT_DIM, a), anchor="rm")
        dr.line([(bx0 + 22, by0 + 48), (bx1 - 22, by0 + 48)], fill=(45, 58, 86, int(170 * alpha)), width=1)

        bullets = [
            (ALICE_RGB, "Start at distance  d₀ = 2   (A at −1,  B at +1)."),
            (BOB_RGB, "Max speed 1; private orientation flipped at random."),
            (LOCK_PURPLE, "Identical randomized algorithm — must break symmetry."),
            (YELLOW_C, f"If unmet after L = {self.run.block_len}, gap stays d = 2 and both redraw."),
        ]
        for i, (dot_c, txt) in enumerate(bullets):
            ry = by0 + 73 + i * 29
            dr.ellipse([bx0 + 26, ry - 4, bx0 + 34, ry + 4], fill=(*dot_c, int(230 * alpha)))
            dr.text((bx0 + 46, ry), txt, font=self.fonts.get("sans", 15), fill=(*TEXT_SUB, a), anchor="lm")

    def _draw_summary_overlay(self, im: Image.Image, dr: ImageDraw.ImageDraw, alpha: float) -> None:
        """Golden Rendezvous summary card occupying the upper-right slot (zero plot occlusion!)."""
        run = self.run
        T = run.meet_time
        ratio = T / run.expected_time
        surv = survival_prob(run, T)
        odds = int(round(1.0 / max(surv, 1e-12)))
        d0 = run.draws[0]

        bx0, by0, bx1, by1 = 1276, 148, 1848, 344
        bw = bx1 - bx0

        a = int(255 * alpha)
        dr.rounded_rectangle([bx0, by0, bx1, by1], radius=18,
                             fill=(13, 21, 34, int(242 * alpha)),
                             outline=(*MEET_GOLD, int(235 * alpha)), width=2)
        dr.text((bx0 + 24, by0 + 31), f"RENDEZVOUS  AT  t = {T}  (x = {run.meet_pos:+d})",
                font=self.fonts.get("sans_b", 20), fill=(*MEET_GOLD, a), anchor="lm")
        tag = "TAIL EVENT" if surv < 0.01 else "TYPICAL RUN"
        tcol = WARN_RED if surv < 0.01 else MEET_TEAL
        dr.rounded_rectangle([bx1 - 128, by0 + 18, bx1 - 20, by0 + 44], radius=10,
                             fill=(*tcol, int(35 * alpha)), outline=(*tcol, int(190 * alpha)), width=1)
        dr.text((bx1 - 74, by0 + 31), tag, font=self.fonts.get("sans_b", 12), fill=(*tcol, a), anchor="mm")
        dr.line([(bx0 + 22, by0 + 56), (bx1 - 22, by0 + 56)], fill=(*MEET_TEAL, int(125 * alpha)), width=1)

        ori_str = f"({'+1' if d0.dir_a > 0 else '−1'}, {'+1' if d0.dir_b > 0 else '−1'})"
        cols = [
            ("vs. Expected Mean", f"{ratio:.2f}×  E[T]", f"E[T] = {run.expected_time:.4f}", MEET_TEAL if ratio <= 1.2 else WARN_RED),
            ("Tail Probability", f"{surv*100:.3f}%" if surv < 0.01 else f"{surv*100:.1f}%",
             f"~1 in {odds:,} runs" if surv < 0.05 else "median = 4 steps", YELLOW_C if surv < 0.01 else ALICE_RGB),
            ("Symmetry Prefix", f"{d0.lcp} moves" if d0.dir_a == d0.dir_b else "opposite",
             f"orient {ori_str}", LOCK_PURPLE if d0.lcp >= 8 else TEXT_MAIN),
        ]
        cw = (bw - 36) / 3.0
        for idx, (hdr, val, sub, vcol) in enumerate(cols):
            cx = bx0 + 18 + cw * (idx + 0.5)
            if idx > 0:
                vx = bx0 + 18 + cw * idx
                dr.line([(vx, by0 + 74), (vx, by1 - 22)], fill=(48, 62, 88, int(140 * alpha)), width=1)
            dr.text((cx, by0 + 88), hdr, font=self.fonts.get("sans", 13), fill=(*TEXT_DIM, a), anchor="mm")
            dr.text((cx, by0 + 124), val, font=self.fonts.get("mono_b", 22), fill=(*vcol, a), anchor="mm")
            dr.text((cx, by0 + 158), sub, font=self.fonts.get("sans", 13), fill=(*TEXT_SUB, a), anchor="mm")

    def _draw_footer(
        self, im: Image.Image, dr: ImageDraw.ImageDraw,
        sim_t: float, has_met: bool, alpha: float
    ) -> None:
        if alpha <= 0.01:
            return
        run = self.run
        T = run.meet_time
        a = int(255 * alpha)

        # Progress bar spanning full width
        px0, px1, py = 76, 1848, 972
        dr.rounded_rectangle([px0, py - 4, px1, py + 4], radius=4, fill=(28, 36, 56, int(220 * alpha)))
        prog = clamp(sim_t / max(T, 1))
        if prog > 0.002:
            fill_x = px0 + (px1 - px0) * prog
            fcol = MEET_TEAL if has_met else ALICE_RGB
            dr.rounded_rectangle([px0, py - 4, fill_x, py + 4], radius=4, fill=(*fcol, int(235 * alpha)))
            dr.ellipse([fill_x - 7, py - 7, fill_x + 7, py + 7],
                       fill=(*(MEET_GOLD if has_met else (255, 255, 255)), a))

        # Key milestone ticks on progress bar
        if run.expected_time < T:
            mx = px0 + (px1 - px0) * (run.expected_time / T)
            dr.line([(mx, py - 11), (mx, py + 11)], fill=(*YELLOW_C, int(220 * alpha)), width=2)
            dr.text((mx, py - 21), f"E[T]={run.expected_time:.2f}", font=self.fonts.get("sans_b", 12),
                    fill=(*YELLOW_C, int(220 * alpha)), anchor="mm")
        for k in range(1, T):
            if run.dists[k] > run.dists[k - 1]:
                wx = px0 + (px1 - px0) * (k / T)
                dr.line([(wx, py - 9), (wx, py + 9)], fill=(*WARN_RED, int(210 * alpha)), width=2)
                if T >= 10:
                    dr.text((wx, py - 20), f"t={k}", font=self.fonts.get("sans", 11),
                            fill=(*WARN_RED, int(210 * alpha)), anchor="mm")

        # Citation strip
        dr.text((76, 1020), "Lean 4 verified  (MathCS.SymmetricRendezvous)  ·  ",
                font=self.fonts.get("sans", 15), fill=(*TEXT_DIM, a), anchor="lm")
        cw = dr.textlength("Lean 4 verified  (MathCS.SymmetricRendezvous)  ·  ", font=self.fonts.get("sans", 15))
        paste_rgba_alpha(im, self.tex_footer_eq, (int(76 + cw), 1009), alpha=alpha * 0.92)

        dr.text((1848, 1020),
                f"strategy_L27_425275.txt  ({run.num_blocks_in_support:,} blocks, L = {run.block_len})  ·  seed = {run.seed}",
                font=self.fonts.get("mono", 14), fill=(*TEXT_DIM, a), anchor="rm")

    # ------------------------------------------------------------------
    # Top-level Frame Dispatch (handles title crossfade & end fade-out)
    # ------------------------------------------------------------------
    def render_frame_rgb(self, wall_t: float) -> bytes:
        tl = self.tl
        if wall_t <= tl.t_title_end:
            im = self.render_title_card(wall_t)
        elif wall_t < tl.t_title_fade:
            u = smooth((wall_t - tl.t_title_end) / (tl.t_title_fade - tl.t_title_end))
            im_t = self.render_title_card(wall_t)
            im_s = self.render_stage(wall_t)
            im = Image.blend(im_t, im_s, u)
        else:
            im = self.render_stage(wall_t)

        if wall_t > tl.t_fade_out:
            fo = smooth((wall_t - tl.t_fade_out) / max(tl.total_dur - tl.t_fade_out, 1e-6))
            arr = np.array(im.convert("RGB"), dtype=np.float32)
            arr *= (1.0 - fo)
            return np.clip(arr, 0, 255).astype(np.uint8).tobytes()

        return im.convert("RGB").tobytes()


# ---------------------------------------------------------------------------
# FFmpeg Resolution & MP4 Encoding Pipeline
# ---------------------------------------------------------------------------

def get_ffmpeg_exe() -> str:
    sys_ff = shutil.which("ffmpeg")
    if sys_ff:
        return sys_ff
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except ImportError as exc:
        raise RuntimeError(
            "ffmpeg not found on PATH and imageio-ffmpeg is not installed. "
            "Run: pip install imageio-ffmpeg"
        ) from exc


def render_video(
    strategy_path: str,
    seed: int,
    output_path: str,
    run_label: Optional[str] = None,
    fps: int = 30,
    hist_scale: str = "auto",
    crf: int = 18,
    with_audio: bool = True,
    preview_dir: Optional[str] = None,
) -> RunResult:
    run = simulate_run(strategy_path, seed)
    tl = build_timeline(run)
    if run_label is None:
        run_label = "Unlucky Run" if run.meet_time >= 15 else "Typical Random Run"

    renderer = RendezvousRenderer(run, tl, run_label=run_label, hist_scale=hist_scale)

    d0 = run.draws[0]
    surv = survival_prob(run, run.meet_time)
    print(
        f"[Sim] seed={seed}  T={run.meet_time}  meet_x={run.meet_pos:+d}  "
        f"ori=({d0.dir_a:+d},{d0.dir_b:+d})  LCP={d0.lcp}  max_d={max(run.dists)}  "
        f"P(T>={run.meet_time})={surv*100:.4f}%  dur={tl.total_dur:.2f}s"
    )

    if preview_dir is not None:
        os.makedirs(preview_dir, exist_ok=True)
        key_times = [
            ("01_title", 1.8),
            ("02_setup", 5.2),
            ("03_mid", 0.5 * (tl.step_starts[0] + tl.t_meet)),
            ("04_pre_meet", tl.step_starts[-1] + 0.35),
            ("05_meet_burst", tl.t_meet + 0.18),
            ("06_summary", tl.t_outro_start + 1.4),
        ]
        # Also include first wrong-way break if one exists
        for k in range(1, run.meet_time):
            if run.dists[k] > run.dists[k - 1]:
                key_times.append((f"03b_break_t{k}", tl.step_move_ends[k - 1] + 0.15))
                break
        for tag, wt in sorted(key_times, key=lambda x: x[1]):
            raw = renderer.render_frame_rgb(wt)
            im = Image.frombytes("RGB", (renderer.W, renderer.H), raw)
            out_png = os.path.join(preview_dir, f"seed{seed}_{tag}.png")
            im.save(out_png)
            print(f"  saved preview -> {out_png}  (wall_t={wt:.2f}s)")
        return run

    ffmpeg = get_ffmpeg_exe()
    os.makedirs(os.path.dirname(os.path.abspath(output_path)), exist_ok=True)
    n_frames = int(math.ceil(tl.total_dur * fps))

    wav_tmp = None
    try:
        cmd = [
            ffmpeg, "-y", "-loglevel", "error",
            "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{renderer.W}x{renderer.H}",
            "-pix_fmt", "rgb24",
            "-r", str(fps),
            "-i", "-",
        ]
        if with_audio:
            fd, wav_tmp = tempfile.mkstemp(suffix=".wav", prefix="rv_audio_")
            os.close(fd)
            synthesize_audio(run, tl, wav_tmp)
            cmd += ["-i", wav_tmp, "-c:a", "aac", "-b:a", "128k", "-shortest"]

        cmd += [
            "-c:v", "libx264",
            "-preset", "medium",
            "-crf", str(crf),
            "-pix_fmt", "yuv420p",
            "-movflags", "+faststart",
            output_path,
        ]

        t0 = time.time()
        proc = subprocess.Popen(cmd, stdin=subprocess.PIPE)
        assert proc.stdin is not None
        for fi in range(n_frames):
            wt = fi / fps
            proc.stdin.write(renderer.render_frame_rgb(wt))
            if (fi + 1) % max(1, n_frames // 8) == 0 or fi + 1 == n_frames:
                el = time.time() - t0
                rate = (fi + 1) / max(el, 1e-6)
                eta = (n_frames - fi - 1) / max(rate, 1e-6)
                print(f"  [{fi+1:4d}/{n_frames}]  {100*(fi+1)/n_frames:5.1f}%  {rate:5.1f} fps  ETA {eta:4.1f}s", flush=True)
        proc.stdin.close()
        rc = proc.wait()
        if rc != 0:
            raise RuntimeError(f"ffmpeg exited with status {rc}")

        size_mb = os.path.getsize(output_path) / (1024 * 1024)
        print(f"[Done] {output_path}  ({size_mb:.2f} MB, {n_frames} frames @ {fps} fps, elapsed {time.time()-t0:.1f}s)")
    finally:
        if wav_tmp and os.path.exists(wav_tmp):
            os.remove(wav_tmp)

    return run


def find_seeds_in_range(strategy_path: str, lo: int, hi: int, max_scan: int = 50_000, top: int = 10) -> None:
    weights, blocks, cum, total, L = load_strategy(strategy_path)
    hits = []
    for s in range(max_scan):
        rng = random.Random(s)
        xa, xb = -1, 1
        dists = [2]
        for _ in range(10):
            da = 1 if rng.randrange(2) == 0 else -1
            db = 1 if rng.randrange(2) == 0 else -1
            wa = blocks[bisect.bisect_right(cum, rng.randrange(total))]
            wb = blocks[bisect.bisect_right(cum, rng.randrange(total))]
            for st in range(L):
                xa += da * (1 if wa[st] == "+" else -1)
                xb += db * (1 if wb[st] == "+" else -1)
                dists.append(abs(xb - xa))
                if xa == xb:
                    break
            if xa == xb:
                break
        t = len(dists) - 1
        if lo <= t <= hi:
            d_changes = sum(1 for i in range(1, len(dists) - 1) if dists[i] != dists[i - 1])
            hits.append((d_changes, max(dists), t, s))
    hits.sort(reverse=True)
    print(f"Found {len(hits)} seeds with {lo} <= T <= {hi} in [0, {max_scan}):")
    for dc, md, t, s in hits[:top]:
        print(f"  seed={s:6d}   T={t:2d}   max_d={md}   distance_changes={dc}")


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Render 3Blue1Brown-style Alpern Symmetric Rendezvous videos.")
    p.add_argument("--strategy", default=DEFAULT_STRATEGY, help="Path to strategy_*.txt file.")
    p.add_argument("--both", action="store_true",
                   help="Render both default videos: typical (seed=42, T=4) and unlucky (seed=37799, T=24).")
    p.add_argument("--seed", type=int, default=42, help="Random seed for single-video mode.")
    p.add_argument("--output", "-o", default=None, help="Output .mp4 path for single-video mode.")
    p.add_argument("--output-dir", default=DEFAULT_VIDEO_DIR, help="Output directory for --both mode.")
    p.add_argument("--label", default=None, help="Custom badge label (e.g. 'Typical Random Run').")
    p.add_argument("--fps", type=int, default=30, help="Frames per second (default: 30).")
    p.add_argument("--crf", type=int, default=18, help="H.264 CRF quality, lower is sharper (default: 18).")
    p.add_argument("--hist-scale", choices=["auto", "linear", "log"], default="auto",
                   help="Y-axis scale for P(T=t) histogram (auto: linear if T<12 else log).")
    p.add_argument("--no-audio", action="store_true", help="Disable synthesized audio cues.")
    p.add_argument("--preview-dir", default=None, help="Save keyframe PNG previews instead of encoding MP4.")
    p.add_argument("--find-range", nargs=2, type=int, metavar=("MIN_T", "MAX_T"),
                   help="Scan seeds and list dramatic runs with meeting time in [MIN_T, MAX_T].")
    p.add_argument("--max-scan", type=int, default=50_000, help="Max seeds scanned for --find-range.")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    if args.find_range is not None:
        find_seeds_in_range(args.strategy, args.find_range[0], args.find_range[1], max_scan=args.max_scan)
        return

    if args.both:
        os.makedirs(args.output_dir, exist_ok=True)
        render_video(
            strategy_path=args.strategy,
            seed=42,
            output_path=os.path.join(args.output_dir, "rendezvous_typical_seed42_t4.mp4"),
            run_label="Typical Random Run",
            fps=args.fps,
            hist_scale="linear",
            crf=args.crf,
            with_audio=not args.no_audio,
            preview_dir=os.path.join(args.preview_dir, "typical") if args.preview_dir else None,
        )
        render_video(
            strategy_path=args.strategy,
            seed=37799,
            output_path=os.path.join(args.output_dir, "rendezvous_unlucky_seed37799_t24.mp4"),
            run_label="Unlucky Long Run",
            fps=args.fps,
            hist_scale="log",
            crf=args.crf,
            with_audio=not args.no_audio,
            preview_dir=os.path.join(args.preview_dir, "unlucky") if args.preview_dir else None,
        )
        return

    out = args.output
    if out is None:
        run_peek = simulate_run(args.strategy, args.seed)
        os.makedirs(args.output_dir, exist_ok=True)
        out = os.path.join(args.output_dir, f"rendezvous_seed{args.seed}_t{run_peek.meet_time}.mp4")

    render_video(
        strategy_path=args.strategy,
        seed=args.seed,
        output_path=out,
        run_label=args.label,
        fps=args.fps,
        hist_scale=args.hist_scale,
        crf=args.crf,
        with_audio=not args.no_audio,
        preview_dir=args.preview_dir,
    )


if __name__ == "__main__":
    main()
