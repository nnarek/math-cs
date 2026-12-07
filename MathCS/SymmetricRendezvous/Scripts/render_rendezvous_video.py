#!/usr/bin/env python3
"""
Minimalist 3Blue1Brown-style video generator for Alpern's Symmetric Rendezvous on the Line.

Shows only two clean elements on a pure flat black (#000000) canvas:
  1. Top:    The 1D real line (axis) with two players (A and B) walking from distance d = 2.
  2. Bottom: One player's exact conditional decision tree (from `strategy_L27_425275.txt`),
             with live markers showing exactly where A and B are in the tree at each step.

For short runs (T <= 6), the complete exact t = 0..6 tree (all 9 branches, covering 81.2%
of all games) is shown statically. For longer runs (T > 6), the tree seamlessly extends
along both players' exact visited branches with all real sibling probabilities, and a
smooth camera glides horizontally to follow them through forced corridors, splits, and meeting.

Usage:
  # Render both reference videos (typical seed=42 T=4, unlucky seed=1103925 T=21):
  python3 render_rendezvous_video.py --both

  # Render a single video:
  python3 render_rendezvous_video.py --seed 42 -o rendezvous_typical_seed42_t4.mp4
  python3 render_rendezvous_video.py --seed 1103925 -o rendezvous_unlucky_seed1103925_t21.mp4

  # Render the standalone decision tree picture (same style as in the video):
  python3 render_rendezvous_video.py --tree-image

  # Scan for unlucky seeds in a chosen step range:
  python3 render_rendezvous_video.py --find-range 20 25 --max-scan 50000

Dependencies:
  pip install numpy pillow matplotlib imageio-ffmpeg
"""

from __future__ import annotations

import argparse
import bisect
import math
import os
import random
import shutil
import subprocess
import tempfile
import time
import wave
from collections import defaultdict
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import numpy as np
from PIL import Image, ImageDraw, ImageFont

# ---------------------------------------------------------------------------
# Paths & Flat Manim / 3Blue1Brown Palette (Pure #000000 Black)
# ---------------------------------------------------------------------------

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
SR_DIR = os.path.dirname(SCRIPT_DIR)
DEFAULT_STRATEGY = os.path.join(SR_DIR, "Certificates", "strategy_L27_425275.txt")
DEFAULT_VIDEO_DIR = os.path.join(SR_DIR, "Videos")
DEFAULT_TREE_IMAGE = os.path.join(SR_DIR, "decision_tree.png")

BLACK = (0, 0, 0)
WHITE = (240, 242, 245)         # #F0F2F5
GRAY_LIGHT = (176, 186, 201)    # #B0BAC9
GRAY_MID = (122, 134, 152)      # #7A8698
GRAY_DIM = (42, 48, 58)         # #2A303A
GRAY_RULE = (34, 39, 48)        # #222730

BLUE_C = (88, 196, 221)         # #58C4DD  Forward (F, +1) & Player A
GOLD_C = (240, 172, 95)         # #F0AC5F  Back (B, -1)
YELLOW_D = (244, 211, 94)       # #F4D35E  Player B & highlight
GREEN_C = (131, 193, 103)       # #83C167  Meet!
RED_C = (252, 98, 85)           # #FC6255  Wrong-way split (d = 4)
PURPLE_C = (154, 114, 172)      # #9A72AC  Mirror lockstep (d = 2)

# ---------------------------------------------------------------------------
# Smooth Rate Functions (Manim-style)
# ---------------------------------------------------------------------------

def clamp(x: float, lo: float = 0.0, hi: float = 1.0) -> float:
    return lo if x < lo else (hi if x > hi else x)


def smooth(t: float) -> float:
    t = clamp(t)
    return t * t * t * (t * (t * 6.0 - 15.0) + 10.0)


def ease_out_cubic(t: float) -> float:
    t = clamp(t)
    return 1.0 - (1.0 - t) ** 3


def walk_ease(t: float) -> float:
    """Gentle physical glide along both the number line and tree curves."""
    t = clamp(t)
    return 0.35 * t + 0.65 * smooth(t)


def lerp(a: float, b: float, u: float) -> float:
    return a + (b - a) * u


def mix_rgb(c1: Tuple[int, int, int], c2: Tuple[int, int, int], u: float) -> Tuple[int, int, int]:
    u = clamp(u)
    return (
        int(round(c1[0] + (c2[0] - c1[0]) * u)),
        int(round(c1[1] + (c2[1] - c1[1]) * u)),
        int(round(c1[2] + (c2[2] - c1[2]) * u)),
    )


def scale_rgb(c: Tuple[int, int, int], f: float) -> Tuple[int, int, int]:
    f = clamp(f)
    return (int(round(c[0] * f)), int(round(c[1] * f)), int(round(c[2] * f)))


# ---------------------------------------------------------------------------
# Strategy Loader & Exact Integer-Weighted Simulator
# ---------------------------------------------------------------------------

@dataclass
class BlockDraw:
    block_num: int
    dir_a: int
    dir_b: int
    idx_a: int
    idx_b: int
    word_a: str
    word_b: str


@dataclass
class RunResult:
    seed: int
    block_len: int
    num_blocks: int
    total_weight: int
    meet_time: int
    meet_pos: int
    path_a: List[int]           # world x_A(t), t = 0..T
    path_b: List[int]           # world x_B(t), t = 0..T
    dists: List[int]            # |x_B(t) - x_A(t)|
    draws: List[BlockDraw]
    pref_w: Dict[str, int]      # exact integer prefix weights


def load_strategy(path: str) -> Tuple[List[int], List[str], List[int], int, int, Dict[str, int]]:
    weights: List[int] = []
    blocks: List[str] = []
    cum: List[int] = []
    pref_w: Dict[str, int] = defaultdict(int)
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
            wi = int(ip) * 10**12 + int((frac + "0" * 12)[:12])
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
            for k in range(1, block_len + 1):
                pref_w[word[:k]] += wi

    if not blocks:
        raise ValueError(f"No blocks loaded from {path}")
    pref_w[""] = total
    return weights, blocks, cum, total, block_len, pref_w


def simulate_run(strategy_path: str, seed: int, max_blocks: int = 12) -> RunResult:
    weights, blocks, cum, total, L, pref_w = load_strategy(strategy_path)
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
        draws.append(BlockDraw(blk + 1, da, db, ia, ib, wa, wb))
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
        raise RuntimeError(f"Seed {seed} did not meet within {max_blocks} blocks")

    return RunResult(
        seed=seed,
        block_len=L,
        num_blocks=len(blocks),
        total_weight=total,
        meet_time=met_time,
        meet_pos=path_a[-1],
        path_a=path_a,
        path_b=path_b,
        dists=[abs(b - a) for a, b in zip(path_a, path_b)],
        draws=draws,
        pref_w=pref_w,
    )


# ---------------------------------------------------------------------------
# Font Pack (Authentic STIX / Computer Modern Serif)
# ---------------------------------------------------------------------------

class FontPack:
    def __init__(self) -> None:
        mpl_ttf = os.path.join(os.path.dirname(matplotlib.__file__), "mpl-data", "fonts", "ttf")
        self.paths = {
            "serif": self._pick([
                os.path.join(mpl_ttf, "STIXGeneral.ttf"),
                os.path.join(mpl_ttf, "DejaVuSerif.ttf"),
                "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf",
            ]),
            "serif_b": self._pick([
                os.path.join(mpl_ttf, "STIXGeneralBol.ttf"),
                os.path.join(mpl_ttf, "DejaVuSerif-Bold.ttf"),
                "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf",
            ]),
            "serif_i": self._pick([
                os.path.join(mpl_ttf, "STIXGeneralItalic.ttf"),
                os.path.join(mpl_ttf, "DejaVuSerif-Italic.ttf"),
                "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf",
            ]),
            "mono": self._pick([
                os.path.join(mpl_ttf, "DejaVuSansMono.ttf"),
                "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf",
            ]),
        }
        self._cache: Dict[Tuple[str, int], ImageFont.FreeTypeFont] = {}

    @staticmethod
    def _pick(cands: List[str]) -> str:
        for p in cands:
            if os.path.exists(p):
                return p
        raise FileNotFoundError(f"Missing fonts: {cands}")

    def get(self, style: str, size: int) -> ImageFont.FreeTypeFont:
        key = (style, size)
        if key not in self._cache:
            self._cache[key] = ImageFont.truetype(self.paths[style], size)
        return self._cache[key]


# ---------------------------------------------------------------------------
# Exact Decision Tree Layout (Static for T <= 6, Seamless Sliding for T > 6)
# ---------------------------------------------------------------------------

@dataclass
class TreeNode:
    key: str            # prefix string inside block ("" at t=0, "+" at t=1, ...)
    depth: int          # integer t in block
    y: float            # vertical world coord (+ is UP!)
    local_pos: int      # sum(+1 for '+', -1 for '-')
    is_choice: bool     # has 2 real outgoing branches in full strategy
    is_stub: bool       # unexpanded untaken sibling leaf (shows subtle "...")
    marg_p: float       # marginal probability from root


@dataclass
class TreeEdge:
    parent: str
    child: str
    depth: int          # child depth (step number 1..L)
    step: str           # '+' (F) or '-' (B)
    cond_p: float       # exact P(child | parent)
    marg_p: float       # exact P(child)
    is_forced: bool     # cond_p == 1.0


@dataclass
class TreeLayout:
    nodes: Dict[str, TreeNode]
    edges: List[TreeEdge]
    max_depth: int
    is_static: bool
    y_full_center: float
    y_full_span: float


def build_block_tree(
    word_a: str,
    word_b: str,
    steps_in_block: int,
    pref_w: Dict[str, int],
    total: int,
    block_len: int,
) -> TreeLayout:
    """
    Build a guaranteed non-crossing layout of the exact single-player decision tree:
      - Always includes the full exact opening tree up to depth 6 (for L=27, exactly 9 leaves).
      - If steps_in_block > 6, extends along player A's and player B's exact visited paths
        up to steps_in_block, adding every real sibling branch with exact conditional probability.
    """
    def has_prefix(s: str) -> bool:
        return pref_w.get(s, 0) > 0

    def local_pos(s: str) -> int:
        return sum(1 if c == "+" else -1 for c in s)

    def children_of(s: str) -> List[str]:
        if len(s) >= block_len:
            return []
        out = []
        if has_prefix(s + "+"):
            out.append(s + "+")
        if has_prefix(s + "-"):
            out.append(s + "-")
        return out

    # Step 1: Collect full opening tree up to depth d_base = min(6, block_len)
    d_base = min(6, block_len)
    base_leaves: List[str] = []

    def dfs_base(s: str) -> None:
        if len(s) == d_base:
            base_leaves.append(s)
            return
        ch = children_of(s)
        if not ch:
            base_leaves.append(s)
            return
        for c in ch:  # '+' before '-' so F branches upward!
            dfs_base(c)

    dfs_base("")
    n_base = len(base_leaves)

    # Evenly spaced vertical positions for base leaves (+ is UP, symmetric around 0)
    node_y: Dict[str, float] = {}
    base_span = 4.95
    if n_base == 1:
        node_y[base_leaves[0]] = 0.0
    else:
        for i, lf in enumerate(base_leaves):
            node_y[lf] = base_span * 0.5 - i * (base_span / (n_base - 1))

    # Internal nodes of base tree
    for d in range(d_base - 1, -1, -1):
        prefs = sorted({lf[:d] for lf in base_leaves})
        for p in prefs:
            ch = [c for c in node_y if len(c) == d + 1 and c.startswith(p)]
            node_y[p] = node_y[ch[0]] if len(ch) == 1 else 0.5 * (min(node_y[c] for c in ch) + max(node_y[c] for c in ch))

    # Polish the iconic 9-leaf L=27 opening positions to match decision_tree.png elegance
    if d_base == 6 and n_base == 9 and "++----" in node_y and "+---++" in node_y:
        fixed_ys = {
            "++---+":  2.42,
            "++----":  1.80,
            "+-+--+":  1.12,
            "+-+---":  0.50,
            "+--++-": -0.18,
            "+--+-+": -0.78,
            "+--+--": -1.36,
            "+---++": -1.96,
            "+----+": -2.50,
            "++":  2.11, "++-":  2.11, "++--":  2.11, "++---":  2.11,
            "+-+": 0.81, "+-+-": 0.81, "+-+--": 0.81,
            "+--": -1.16, "+--+": -0.77, "+---": -2.23,
            "+-": -0.36, "+": 0.16, "": 0.16,
        }
        for k, v in fixed_ys.items():
            if k in node_y:
                node_y[k] = v

    stub_keys = set()
    is_static = (steps_in_block <= d_base)

    # Step 2: If run extends past depth 6, attach exact spine + real siblings cleanly!
    if not is_static:
        # Mark unvisited base leaves at depth 6 as stub leaves
        vis_a_set = {word_a[:k] for k in range(steps_in_block + 1)}
        vis_b_set = {word_b[:k] for k in range(steps_in_block + 1)}
        for lf in base_leaves:
            if lf not in vis_a_set and lf not in vis_b_set:
                stub_keys.add(lf)

        # Find first divergence depth (1-based)
        split_d = steps_in_block + 1
        for k in range(1, steps_in_block + 1):
            if word_a[k - 1] != word_b[k - 1]:
                split_d = k
                break

        def add_sibling(parent_key: str, taken_char: str, spine_y: float, sib_offset: float) -> None:
            sib_char = "-" if taken_char == "+" else "+"
            sk = parent_key + sib_char
            if has_prefix(sk) and sk not in node_y:
                node_y[sk] = spine_y + (sib_offset if sib_char == "+" else -sib_offset)
                stub_keys.add(sk)

        if split_d > d_base:
            # Shared spine at depth d_base .. split_d - 1
            spine_y = node_y[word_a[:d_base]]
            for k in range(d_base + 1, min(split_d, steps_in_block + 1)):
                pk = word_a[:k - 1]
                ch_char = word_a[k - 1]
                node_y[word_a[:k]] = spine_y
                add_sibling(pk, ch_char, spine_y, sib_offset=1.08)

            # Fork at split_d (if they split inside this block)
            if split_d <= steps_in_block:
                sep = 1.48
                a_is_up = (word_a[split_d - 1] == "+")
                ya = spine_y + (sep if a_is_up else -sep)
                yb = spine_y + (-sep if a_is_up else sep)
                node_y[word_a[:split_d]] = ya
                node_y[word_b[:split_d]] = yb
                for k in range(split_d + 1, steps_in_block + 1):
                    node_y[word_a[:k]] = ya
                    add_sibling(word_a[:k - 1], word_a[k - 1], ya, sib_offset=0.82)
                    node_y[word_b[:k]] = yb
                    add_sibling(word_b[:k - 1], word_b[k - 1], yb, sib_offset=0.82)
        else:
            # Already split at or before depth 6: glide smoothly to well-separated lanes
            ya0 = node_y[word_a[:d_base]]
            yb0 = node_y[word_b[:d_base]]
            mid_y = 0.5 * (ya0 + yb0)
            sep = 1.48
            a_is_up = (ya0 >= yb0)
            ya_tgt = mid_y + (sep if a_is_up else -sep)
            yb_tgt = mid_y + (-sep if a_is_up else sep)
            for k in range(d_base + 1, steps_in_block + 1):
                u = clamp((k - d_base) / 2.0)
                ya = lerp(ya0, ya_tgt, smooth(u))
                yb = lerp(yb0, yb_tgt, smooth(u))
                node_y[word_a[:k]] = ya
                add_sibling(word_a[:k - 1], word_a[k - 1], ya, sib_offset=0.82)
                node_y[word_b[:k]] = yb
                add_sibling(word_b[:k - 1], word_b[k - 1], yb, sib_offset=0.82)

        # Optional 1-step subtle lookahead stubs past final node if < block_len
        if steps_in_block < block_len:
            for w in ({word_a[:steps_in_block], word_b[:steps_in_block]}):
                sy = node_y[w]
                chs = children_of(w)
                if len(chs) == 1:
                    node_y[chs[0]] = sy
                    stub_keys.add(chs[0])
                elif len(chs) == 2:
                    node_y[chs[0]] = sy + 0.62
                    node_y[chs[1]] = sy - 0.62
                    stub_keys.add(chs[0])
                    stub_keys.add(chs[1])

    # Build TreeNode and TreeEdge tables
    nodes: Dict[str, TreeNode] = {}
    edges: List[TreeEdge] = []
    for k, yv in node_y.items():
        chs = children_of(k)
        nodes[k] = TreeNode(
            key=k,
            depth=len(k),
            y=yv,
            local_pos=local_pos(k),
            is_choice=(len(chs) == 2) or (len(k) == 0),
            is_stub=(k in stub_keys),
            marg_p=pref_w[k] / total,
        )
        if len(k) > 0:
            par = k[:-1]
            cp = pref_w[k] / pref_w[par]
            edges.append(TreeEdge(
                parent=par,
                child=k,
                depth=len(k),
                step=k[-1],
                cond_p=cp,
                marg_p=pref_w[k] / total,
                is_forced=(cp > 0.9999),
            ))

    max_depth = max(n.depth for n in nodes.values())
    return TreeLayout(
        nodes=nodes,
        edges=edges,
        max_depth=max_depth,
        is_static=is_static,
        y_full_center=-0.04,
        y_full_span=5.75,
    )


# ---------------------------------------------------------------------------
# Timeline / Pacing Builder
# ---------------------------------------------------------------------------

@dataclass
class Timeline:
    t_intro_end: float
    step_starts: List[float]
    step_move_ends: List[float]
    step_ends: List[float]
    t_meet: float
    t_fade_out: float
    total_dur: float


def build_timeline(run: RunResult) -> Timeline:
    T = run.meet_time
    t_intro_end = 2.0
    starts: List[float] = []
    move_ends: List[float] = []
    ends: List[float] = []
    cur = t_intro_end

    for k in range(1, T + 1):
        d_prev = run.dists[k - 1]
        d_cur = run.dists[k]
        is_final = (k == T)
        is_wrong = (d_cur > d_prev)

        # Check if both players are on a forced 100% step (no coin flip to read!)
        blk = (k - 1) // run.block_len
        st = (k - 1) % run.block_len
        drw = run.draws[blk]
        pa = drw.word_a[:st + 1]
        pb = drw.word_b[:st + 1]
        ca = run.pref_w[pa] / run.pref_w[pa[:-1]]
        cb = run.pref_w[pb] / run.pref_w[pb[:-1]]
        both_forced = (ca > 0.9999 and cb > 0.9999)

        if T <= 6:
            if is_final:
                mv, ps = 1.65, 0.35
            elif k == 1:
                mv, ps = 1.15, 0.55
            elif both_forced:
                mv, ps = 0.95, 0.35
            else:
                mv, ps = 1.30, 0.72
        elif T <= 12:
            if is_final:
                mv, ps = 1.50, 0.35
            elif is_wrong:
                mv, ps = 1.10, 0.55
            elif both_forced:
                mv, ps = 0.65, 0.22
            else:
                mv, ps = 0.90, 0.38
        else:
            # Long run: calm readable rhythm — slow down on splits & meeting, flow through lockstep
            if is_final:
                mv, ps = 1.55, 0.35
            elif is_wrong:
                mv, ps = 1.05, 0.55
            elif d_prev > 2 and d_cur == 2:
                mv, ps = 0.82, 0.32
            elif k == 2:
                mv, ps = 0.95, 0.40
            elif k <= 5 and both_forced:
                mv, ps = 0.56, 0.16
            elif both_forced:
                mv, ps = 0.46, 0.12
            elif k >= T - 2:
                mv, ps = 0.80, 0.30
            elif k < T and run.dists[k + 1] > run.dists[k]:
                mv, ps = 0.65, 0.34
            else:
                mv, ps = 0.54, 0.20

        starts.append(cur)
        move_ends.append(cur + mv)
        ends.append(cur + mv + ps)
        cur += mv + ps

    t_meet = move_ends[-1]
    t_fade_out = t_meet + 3.6
    total_dur = t_fade_out + 0.85
    return Timeline(t_intro_end, starts, move_ends, ends, t_meet, t_fade_out, total_dur)


def eval_sim_time(tl: Timeline, wall_t: float) -> Tuple[float, int, bool, bool]:
    """Return (sim_t, active_step, in_pause_before_next, has_met)."""
    T = len(tl.step_starts)
    if wall_t <= tl.step_starts[0]:
        return 0.0, 0, True, False
    if wall_t >= tl.t_meet:
        return float(T), T, False, True
    for i in range(T):
        s0, sm, s1 = tl.step_starts[i], tl.step_move_ends[i], tl.step_ends[i]
        if wall_t < sm:
            u = (wall_t - s0) / max(sm - s0, 1e-6)
            return i + walk_ease(u), i + 1, False, False
        if wall_t < s1:
            return float(i + 1), i + 1, True, False
    return float(T), T, False, True


# ---------------------------------------------------------------------------
# Soft, Minimal Synthesized Audio (optional, disable with --no-audio)
# ---------------------------------------------------------------------------

def synthesize_audio(run: RunResult, tl: Timeline, wav_path: str, sr: int = 44100) -> None:
    n = int(math.ceil(tl.total_dur * sr))
    buf_l = np.zeros(n, dtype=np.float32)
    buf_r = np.zeros(n, dtype=np.float32)

    def add_tone(t0: float, freq: float, dur: float, amp: float, pan: float = 0.0,
                 decay: float = 10.0, h2: float = 0.12) -> None:
        i0 = int(t0 * sr)
        length = int(dur * sr)
        if i0 >= n or length <= 0:
            return
        i1 = min(n, i0 + length)
        tt = np.arange(i1 - i0, dtype=np.float32) / sr
        env = np.clip(tt / 0.008, 0.0, 1.0) * np.exp(-decay * tt) * np.clip((dur - tt) / 0.02, 0.0, 1.0)
        sig = (np.sin(2.0 * math.pi * freq * tt) + h2 * np.sin(4.0 * math.pi * freq * tt)) * (env * amp)
        buf_l[i0:i1] += sig * math.sqrt(0.5 * (1.0 - pan))
        buf_r[i0:i1] += sig * math.sqrt(0.5 * (1.0 + pan))

    scale = [293.66, 329.63, 369.99, 440.00, 493.88, 587.33]
    for k in range(1, run.meet_time):
        t_land = tl.step_move_ends[k - 1]
        d_prev, d_cur = run.dists[k - 1], run.dists[k]
        if d_cur > d_prev:
            add_tone(t_land - 0.02, 220.0, 0.55, 0.055, pan=-0.2, decay=4.8)
            add_tone(t_land, 207.65, 0.55, 0.048, pan=+0.2, decay=4.8)
        elif d_cur < d_prev:
            add_tone(t_land - 0.01, 440.0, 0.35, 0.048, pan=0.0, decay=7.5)
        else:
            idx = (run.path_a[k] + run.path_b[k] + 10) % len(scale)
            add_tone(t_land - 0.01, scale[idx], 0.20, 0.036, pan=-0.12 if k % 2 == 0 else 0.12, decay=14.0)

    # Gentle warm harmonic triad on meeting
    for f, a, p, off in [
        (293.66, 0.075, -0.2, 0.00),
        (369.99, 0.060, +0.2, 0.02),
        (440.00, 0.060, -0.1, 0.04),
        (587.33, 0.040, +0.1, 0.07),
    ]:
        add_tone(tl.t_meet + off, f, 3.2, a, pan=p, decay=1.35)

    fo0 = int(tl.t_fade_out * sr)
    if fo0 < n:
        fade = np.linspace(1.0, 0.0, n - fo0, dtype=np.float32)
        buf_l[fo0:] *= fade
        buf_r[fo0:] *= fade

    stereo = np.stack([buf_l, buf_r], axis=-1)
    peak = float(np.max(np.abs(stereo)))
    if peak > 0.65:
        stereo *= 0.65 / peak
    pcm = (np.clip(stereo, -1.0, 1.0) * 32767.0).astype(np.int16)
    with wave.open(wav_path, "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(pcm.tobytes())


# ---------------------------------------------------------------------------
# Flat Supersampled Vector Helpers (Pure 3Blue1Brown / Manim Aesthetic)
# ---------------------------------------------------------------------------

def bezier_sample(x0: float, y0: float, x1: float, y1: float, n: int = 36, tension: float = 0.48) -> List[Tuple[float, float]]:
    dx = (x1 - x0) * tension
    cx0, cx1 = x0 + dx, x1 - dx
    pts: List[Tuple[float, float]] = []
    for i in range(n + 1):
        u = i / n
        om = 1.0 - u
        x = (om ** 3) * x0 + 3.0 * (om ** 2) * u * cx0 + 3.0 * om * (u ** 2) * cx1 + (u ** 3) * x1
        y = (om ** 3) * y0 + 3.0 * (om ** 2) * u * y0 + 3.0 * om * (u ** 2) * y1 + (u ** 3) * y1
        pts.append((x, y))
    return pts


def bezier_point(x0: float, y0: float, x1: float, y1: float, u: float, tension: float = 0.48) -> Tuple[float, float]:
    dx = (x1 - x0) * tension
    om = 1.0 - u
    x = (om ** 3) * x0 + 3.0 * (om ** 2) * u * (x0 + dx) + 3.0 * om * (u ** 2) * (x1 - dx) + (u ** 3) * x1
    y = (om ** 3) * y0 + 3.0 * (om ** 2) * u * y0 + 3.0 * om * (u ** 2) * y1 + (u ** 3) * y1
    return x, y


def bezier_partial(x0: float, y0: float, x1: float, y1: float, u_end: float, n: int = 28, tension: float = 0.48) -> List[Tuple[float, float]]:
    u_end = clamp(u_end)
    if u_end <= 1e-4:
        return []
    steps = max(4, int(math.ceil(n * u_end)))
    return [bezier_point(x0, y0, x1, y1, (i / steps) * u_end, tension) for i in range(steps + 1)]


def draw_dashed_polyline(
    dr: ImageDraw.ImageDraw,
    pts: List[Tuple[float, float]],
    color: Tuple[int, int, int],
    width: int,
    dash_len: float,
    gap_len: float,
) -> None:
    """Arc-length-uniform dashed curve drawing (for 2x SSAA canvas)."""
    if len(pts) < 2:
        return
    period = dash_len + gap_len
    acc = 0.0
    cur_seg: List[Tuple[float, float]] = []
    for i in range(len(pts) - 1):
        ax, ay = pts[i]
        bx, by = pts[i + 1]
        seg_l = math.hypot(bx - ax, by - ay)
        if seg_l < 1e-6:
            continue
        pos = 0.0
        while pos < seg_l:
            phase = acc % period
            on = phase < dash_len
            rem_phase = (dash_len - phase) if on else (period - phase)
            take = min(rem_phase, seg_l - pos)
            u0 = pos / seg_l
            u1 = (pos + take) / seg_l
            p0 = (ax + (bx - ax) * u0, ay + (by - ay) * u0)
            p1 = (ax + (bx - ax) * u1, ay + (by - ay) * u1)
            if on:
                if not cur_seg:
                    cur_seg.append(p0)
                cur_seg.append(p1)
                if phase + take >= dash_len - 1e-5:
                    if len(cur_seg) >= 2:
                        dr.line(cur_seg, fill=color, width=width, joint="curve")
                    cur_seg = []
            pos += take
            acc += take
    if len(cur_seg) >= 2:
        dr.line(cur_seg, fill=color, width=width, joint="curve")


def draw_arrow_icon(
    dr: ImageDraw.ImageDraw, cx: float, cy: float, direction: int,
    color: Tuple[int, int, int], length: float = 18.0, head: float = 6.0, width: int = 2
) -> None:
    """Flat crisp vector horizontal arrow (no Unicode glyph dependency)."""
    x_tail = cx - direction * (length * 0.5)
    x_tip = cx + direction * (length * 0.5)
    x_base = x_tip - direction * head
    dr.line([(x_tail, cy), (x_base, cy)], fill=color, width=width)
    dr.polygon([(x_tip, cy), (x_base, cy - head * 0.68), (x_base, cy + head * 0.68)], fill=color)


def make_flat_person_sprite(rgb: Tuple[int, int, int], ss: int = 4) -> Image.Image:
    """Ultra-minimalist flat Manim-style person silhouette (zero glow, zero gloss)."""
    W, H = 44, 68
    im = Image.new("RGBA", (W * ss, H * ss), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    cx = (W * ss) / 2.0

    # Simple flat circular head
    hr = 8.4 * ss
    hy = 13.5 * ss
    d.ellipse([cx - hr, hy - hr, cx + hr, hy + hr], fill=(*rgb, 255))

    # Clean flat rounded torso / legs
    d.rounded_rectangle(
        [cx - 12.2 * ss, 25.5 * ss, cx + 12.2 * ss, 63.0 * ss],
        radius=10.5 * ss, fill=(*rgb, 255)
    )
    # Subtle notch at base suggesting two legs
    d.polygon([
        (cx - 2.6 * ss, 64.0 * ss),
        (cx + 2.6 * ss, 64.0 * ss),
        (cx, 48.0 * ss),
    ], fill=(0, 0, 0, 255))

    return im.resize((W, H), Image.Resampling.LANCZOS)


def make_flat_dot_sprite(rgb: Tuple[int, int, int], radius: int = 11, border: int = 2, ss: int = 4) -> Image.Image:
    """Razor-sharp 4x supersampled solid circular marker with crisp black ring."""
    sz = 2 * (radius + border + 1)
    im = Image.new("RGBA", (sz * ss, sz * ss), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    c = (sz * ss) / 2.0
    ro = (radius + border) * ss
    ri = radius * ss
    d.ellipse([c - ro, c - ro, c + ro, c + ro], fill=(0, 0, 0, 255))
    d.ellipse([c - ri, c - ri, c + ri, c + ri], fill=(*rgb, 255))
    return im.resize((sz, sz), Image.Resampling.LANCZOS)


# ---------------------------------------------------------------------------
# Minimalist Flat-Black 3Blue1Brown Renderer (1920 x 1080)
# ---------------------------------------------------------------------------

class MinimalistRenderer:
    def __init__(self, run: RunResult, tl: Timeline, width: int = 1920, height: int = 1080) -> None:
        self.run = run
        self.tl = tl
        self.W = width
        self.H = height
        self.SS = 2  # 2x supersampling for silky anti-aliased flat curves & circles

        self.fonts = FontPack()
        self.person_a = make_flat_person_sprite(BLUE_C, ss=4)
        self.person_b = make_flat_person_sprite(YELLOW_D, ss=4)
        self.dot_a = make_flat_dot_sprite(BLUE_C, radius=11, border=2, ss=4)
        self.dot_b = make_flat_dot_sprite(YELLOW_D, radius=11, border=2, ss=4)

        # Pre-build exact tree layout for each renewal block used in the run
        self.block_trees: List[TreeLayout] = []
        rem = run.meet_time
        for drw in run.draws:
            st_cnt = min(rem, run.block_len)
            self.block_trees.append(
                build_block_tree(drw.word_a, drw.word_b, st_cnt, run.pref_w, run.total_weight, run.block_len)
            )
            rem -= st_cnt

        # Axis geometry (top band)
        self.axis_x0 = 210.0
        self.axis_x1 = 1710.0
        self.axis_y = 228.0
        all_x = run.path_a + run.path_b
        self.xmin = min(all_x) - 1
        self.xmax = max(all_x) + 1
        while self.xmax - self.xmin < 6:
            self.xmin -= 1
            self.xmax += 1

        # Tree viewport geometry (bottom band)
        self.tree_x0 = 135.0
        self.tree_x1 = 1785.0
        self.tree_top = 428.0
        self.tree_bot = 1002.0
        self.tree_mid_y = 0.5 * (self.tree_top + self.tree_bot)
        self.tree_h = self.tree_bot - self.tree_top

        # Horizontal soft fade mask on left/right edges when camera pans
        fade_w = 115
        ramp = np.ones((1, width, 1), dtype=np.float32)
        edge_l = np.linspace(0.0, 1.0, fade_w, dtype=np.float32) ** 1.4
        ramp[0, :fade_w, 0] = edge_l
        ramp[0, width - fade_w:, 0] = edge_l[::-1]
        self.horiz_mask = ramp

    def ax_x(self, x: float) -> float:
        return self.axis_x0 + (x - self.xmin) / (self.xmax - self.xmin) * (self.axis_x1 - self.axis_x0)

    def interp_world_x(self, path: List[int], sim_t: float) -> float:
        if sim_t <= 0.0:
            return float(path[0])
        T = len(path) - 1
        if sim_t >= T:
            return float(path[-1])
        k = int(math.floor(sim_t))
        return lerp(float(path[k]), float(path[k + 1]), sim_t - k)

    def camera_params(self, tree: TreeLayout, blk_t: float, steps_in_blk: int, word_a: str, word_b: str) -> Tuple[float, float, float, float]:
        """Return (cam_t_left, cam_t_span, cam_y_center, cam_y_span)."""
        if tree.is_static:
            return -0.22, 6.48, tree.y_full_center, tree.y_full_span

        t_span = 6.45
        max_left = max(-0.20, steps_in_blk - t_span + 0.42)

        # Stay gracefully settled on opening tree t = 0..6 until blk_t crosses 2.8, then glide!
        if blk_t <= 2.8:
            t_left = -0.20
        else:
            raw_left = blk_t - 3.00
            blend = smooth((blk_t - 2.8) / 2.2)
            t_left = lerp(-0.20, min(raw_left, max_left), blend)

        # Smooth vertical camera tracking toward active midpoint of A & B
        k0 = min(steps_in_blk, int(math.floor(blk_t)))
        k1 = min(steps_in_blk, k0 + 1)
        fr = blk_t - math.floor(blk_t) if k1 > k0 else 0.0
        ya = lerp(tree.nodes[word_a[:k0]].y, tree.nodes[word_a[:k1]].y, fr)
        yb = lerp(tree.nodes[word_b[:k0]].y, tree.nodes[word_b[:k1]].y, fr)
        mid_ab = 0.5 * (ya + yb)
        v_blend = smooth((blk_t - 2.8) / 2.6)
        cam_y = lerp(tree.y_full_center, mid_ab, v_blend)

        # Slightly wider vertical span when A & B are split apart so all siblings breathe
        sep_ab = abs(ya - yb)
        y_span_active = max(4.35, sep_ab + 2.75)
        y_span = lerp(tree.y_full_span, y_span_active, v_blend)
        return t_left, t_span, cam_y, y_span

    def render_frame_rgb(self, wall_t: float) -> bytes:
        run = self.run
        tl = self.tl
        T = run.meet_time
        W, H, S = self.W, self.H, self.SS

        intro_a = smooth(wall_t / 0.85)
        axis_grow = ease_out_cubic(clamp(wall_t / 0.90))
        people_a = smooth((wall_t - 0.35) / 0.65)
        tree_a = smooth((wall_t - 0.55) / 0.85)
        fade_out = 1.0 - smooth((wall_t - tl.t_fade_out) / max(tl.total_dur - tl.t_fade_out, 1e-6)) if wall_t > tl.t_fade_out else 1.0
        master_a = fade_out

        sim_t, active_step, in_pause, has_met = eval_sim_time(tl, wall_t)
        blk_idx = min(len(run.draws) - 1, int(math.floor(max(0.0, sim_t - 1e-6))) // run.block_len) if sim_t > 0 else 0
        blk_start = blk_idx * run.block_len
        blk_t = clamp(sim_t - blk_start, 0.0, float(min(run.block_len, T - blk_start)))
        steps_in_blk = min(run.block_len, T - blk_start)
        drw = run.draws[blk_idx]
        tree = self.block_trees[blk_idx]

        # Camera transform for tree
        t_left, t_span, cam_y, y_span = self.camera_params(tree, blk_t, steps_in_blk, drw.word_a, drw.word_b)
        px_per_t = (self.tree_x1 - self.tree_x0) / t_span
        px_per_y = self.tree_h / y_span

        def tx(d: float) -> float:
            return self.tree_x0 + (d - t_left) * px_per_t

        def ty(y_world: float) -> float:
            return self.tree_mid_y - (y_world - cam_y) * px_per_y

        # Current continuous position along tree for A and B
        k_done = int(math.floor(blk_t + 1e-6))
        k_floor = min(steps_in_blk, int(math.floor(blk_t)))
        k_frac = blk_t - k_floor if k_floor < steps_in_blk else 0.0
        next_step_d = k_floor + 1 if k_floor < steps_in_blk else -1

        pref_a_cur = drw.word_a[:k_floor]
        pref_b_cur = drw.word_b[:k_floor]
        same_so_far = (pref_a_cur == pref_b_cur)
        same_this_edge = same_so_far and (
            k_floor >= steps_in_blk or drw.word_a[k_floor] == drw.word_b[k_floor]
        )

        # ------------------------------------------------------------------
        # 2x Supersampled Flat Vector Pass (pure #000000 black)
        # ------------------------------------------------------------------
        ss_im = Image.new("RGB", (W * S, H * S), BLACK)
        sd = ImageDraw.Draw(ss_im)

        # Subtle vertical column dotted hairlines in tree band
        t_vis_lo = max(0, int(math.floor(t_left)) - 1)
        t_vis_hi = min(tree.max_depth, int(math.ceil(t_left + t_span)) + 1)
        if tree_a > 0.01:
            col_grid = scale_rgb(GRAY_DIM, tree_a * 0.72)
            for td in range(t_vis_lo, t_vis_hi + 1):
                gx = tx(td) * S
                if 0 <= gx <= W * S:
                    yy = int(self.tree_top * S)
                    y_end = int(self.tree_bot * S)
                    while yy < y_end:
                        sd.line([(gx, yy), (gx, min(yy + 5 * S, y_end))], fill=col_grid, width=max(1, S // 2))
                        yy += 13 * S

        # Draw Tree Edges (2x SSAA flat Bezier curves)
        taken_a_edges = {drw.word_a[:j] for j in range(1, k_floor + 1)}
        taken_b_edges = {drw.word_b[:j] for j in range(1, k_floor + 1)}
        active_a_edge = drw.word_a[:k_floor + 1] if (k_frac > 1e-4 and k_floor < steps_in_blk) else ""
        active_b_edge = drw.word_b[:k_floor + 1] if (k_frac > 1e-4 and k_floor < steps_in_blk) else ""

        if tree_a > 0.01:
            for e in tree.edges:
                if e.depth < t_vis_lo or e.depth - 1 > t_vis_hi:
                    continue
                pn = tree.nodes[e.parent]
                cn = tree.nodes[e.child]
                x0, y0 = tx(pn.depth) * S, ty(pn.y) * S
                x1, y1 = tx(cn.depth) * S, ty(cn.y) * S
                if max(x0, x1) < -40 or min(x0, x1) > W * S + 40:
                    continue

                base_col = BLUE_C if e.step == "+" else GOLD_C
                # Is this edge reachable from current A or B, already taken, or pruned past?
                in_a = (e.child in taken_a_edges)
                in_b = (e.child in taken_b_edges)
                is_next_cand = (e.depth == next_step_d and (e.parent == pref_a_cur or e.parent == pref_b_cur))
                future_reach = (e.depth > k_floor and (e.child.startswith(pref_a_cur) or e.child.startswith(pref_b_cur)))

                if in_a or in_b:
                    dim = 0.28  # drawn sharply in the twin-trail pass right above!
                elif is_next_cand:
                    dim = 0.90 if in_pause else 0.72
                elif future_reach:
                    dim = 0.56 if not cn.is_stub else 0.44
                else:
                    # Pruned branch (neither player took it)
                    dim = 0.25

                if e.is_forced and e.depth >= 2:
                    dim *= 0.86

                col = scale_rgb(base_col, dim * tree_a)
                lw = max(2, int(round((1.55 + 2.45 * math.sqrt(max(e.marg_p, 0.02))) * S)))
                if not tree.is_static and e.depth > 6:
                    lw = max(2, int(round((1.85 + 1.35 * e.cond_p) * S)))

                pts = bezier_sample(x0, y0, x1, y1, n=32)
                if e.is_forced and e.depth >= 2:
                    draw_dashed_polyline(sd, pts, col, width=lw, dash_len=11.0 * S, gap_len=7.5 * S)
                else:
                    sd.line(pts, fill=col, width=lw, joint="curve")

            # Highlighted Player Trails (crisp flat twin tracks when shared, separate once split!)
            trail_w = int(round(3.6 * S))
            off_twin = 4.2 * S

            for j in range(1, min(k_floor + 2, steps_in_blk + 1)):
                if j <= k_floor:
                    u_end = 1.0
                elif k_frac > 1e-4:
                    u_end = k_frac
                else:
                    break
                if j < t_vis_lo or j - 1 > t_vis_hi:
                    continue

                ka = drw.word_a[:j]
                kb = drw.word_b[:j]
                if ka == kb:
                    pn, cn = tree.nodes[ka[:-1]], tree.nodes[ka]
                    x0, y0 = tx(pn.depth) * S, ty(pn.y) * S
                    x1, y1 = tx(cn.depth) * S, ty(cn.y) * S
                    pts_a = bezier_partial(x0, y0 - off_twin, x1, y1 - off_twin, u_end)
                    pts_b = bezier_partial(x0, y0 + off_twin, x1, y1 + off_twin, u_end)
                    forced = (run.pref_w[ka] == run.pref_w[ka[:-1]] and j >= 2)
                    if forced:
                        draw_dashed_polyline(sd, pts_a, scale_rgb(BLUE_C, tree_a), trail_w, 12.0 * S, 6.5 * S)
                        draw_dashed_polyline(sd, pts_b, scale_rgb(YELLOW_D, tree_a), trail_w, 12.0 * S, 6.5 * S)
                    else:
                        if len(pts_a) >= 2:
                            sd.line(pts_a, fill=scale_rgb(BLUE_C, tree_a), width=trail_w, joint="curve")
                        if len(pts_b) >= 2:
                            sd.line(pts_b, fill=scale_rgb(YELLOW_D, tree_a), width=trail_w, joint="curve")
                else:
                    for key_p, pcol, y_start_off in [
                        (ka, BLUE_C, -off_twin if drw.word_a[:j - 1] == drw.word_b[:j - 1] else 0.0),
                        (kb, YELLOW_D, +off_twin if drw.word_a[:j - 1] == drw.word_b[:j - 1] else 0.0),
                    ]:
                        pn, cn = tree.nodes[key_p[:-1]], tree.nodes[key_p]
                        x0, y0 = tx(pn.depth) * S, ty(pn.y) * S + y_start_off
                        x1, y1 = tx(cn.depth) * S, ty(cn.y) * S
                        pts_p = bezier_partial(x0, y0, x1, y1, u_end)
                        forced = (run.pref_w[key_p] == run.pref_w[key_p[:-1]] and j >= 2)
                        if forced:
                            draw_dashed_polyline(sd, pts_p, scale_rgb(pcol, tree_a), trail_w + S, 12.0 * S, 6.5 * S)
                        elif len(pts_p) >= 2:
                            sd.line(pts_p, fill=scale_rgb(pcol, tree_a), width=trail_w + S, joint="curve")

            # Tree Node Circles (crisp black interior, clean flat ring)
            vis_a_nodes = {drw.word_a[:j] for j in range(k_done + 1)}
            vis_b_nodes = {drw.word_b[:j] for j in range(k_done + 1)}
            for k, nd in tree.nodes.items():
                if nd.depth < t_vis_lo or nd.depth > t_vis_hi:
                    continue
                nx, ny = tx(nd.depth) * S, ty(nd.y) * S
                if nx < -40 or nx > W * S + 40:
                    continue
                if nd.is_stub:
                    # Subtle small unexpanded leaf dot
                    reach = (nd.depth > k_floor and (k.startswith(pref_a_cur) or k.startswith(pref_b_cur)))
                    scol = scale_rgb(GRAY_MID, (0.65 if reach else 0.24) * tree_a)
                    sr = 4.2 * S
                    sd.ellipse([nx - sr, ny - sr, nx + sr, ny + sr], fill=BLACK, outline=scol, width=max(2, int(1.5 * S)))
                    continue

                on_a = k in vis_a_nodes
                on_b = k in vis_b_nodes
                reach = (nd.depth >= k_floor and (k.startswith(pref_a_cur) or k.startswith(pref_b_cur)))
                r = (16.5 if (nd.is_choice or nd.depth <= 1) else 14.0) * S
                if has_met and (k == drw.word_a[:steps_in_blk] or k == drw.word_b[:steps_in_blk]):
                    ring_c = GREEN_C
                    rw = int(3.0 * S)
                elif on_a and on_b:
                    ring_c = WHITE
                    rw = int(2.4 * S)
                elif on_a:
                    ring_c = BLUE_C
                    rw = int(2.6 * S)
                elif on_b:
                    ring_c = YELLOW_D
                    rw = int(2.6 * S)
                elif reach:
                    ring_c = scale_rgb(WHITE if nd.is_choice else GRAY_LIGHT, 0.80)
                    rw = int(2.0 * S) if nd.is_choice else int(1.5 * S)
                else:
                    ring_c = scale_rgb(GRAY_MID, 0.26)
                    rw = int(1.4 * S)
                sd.ellipse([nx - r, ny - r, nx + r, ny + r],
                           fill=BLACK, outline=scale_rgb(ring_c, tree_a), width=max(2, rw))

            # Subtle flat green meeting rings around A & B's final tree nodes
            if has_met:
                dt = wall_t - tl.t_meet
                u_ring = dt / 1.15
                if 0.0 < u_ring < 1.0:
                    rr = (18.0 + ease_out_cubic(u_ring) * 34.0) * S
                    rc = scale_rgb(GREEN_C, (1.0 - u_ring) ** 1.4)
                    for fk in {drw.word_a[:steps_in_blk], drw.word_b[:steps_in_blk]}:
                        fnd = tree.nodes[fk]
                        fnx, fny = tx(fnd.depth) * S, ty(fnd.y) * S
                        sd.ellipse([fnx - rr, fny - rr, fnx + rr, fny + rr], outline=rc, width=max(2, int(2.4 * S)))

        # Compute live continuous player dot positions ON the tree
        def player_tree_xy(word: str, is_a: bool) -> Tuple[float, float]:
            if k_floor >= steps_in_blk or k_frac <= 1e-5:
                nd = tree.nodes[word[:k_floor]]
                x, y = tx(nd.depth), ty(nd.y)
                if pref_a_cur == pref_b_cur:
                    y += (-24.5 if is_a else 24.5)
                else:
                    y += (-24.5 if is_a else 24.5)
                return x, y
            pk = word[:k_floor]
            ck = word[:k_floor + 1]
            pn, cn = tree.nodes[pk], tree.nodes[ck]
            px, py = bezier_point(tx(pn.depth), ty(pn.y), tx(cn.depth), ty(cn.y), k_frac)
            if same_this_edge:
                py += (-16.0 if is_a else 16.0)
            elif same_so_far:
                # Smoothly peel off from +-16px twin offset to centered on own branch
                off = (1.0 - smooth(k_frac)) * (-16.0 if is_a else 16.0)
                py += off
            return px, py

        # Compute live player dot coordinates (composited AFTER edge labels so dots never get clipped!)
        pax_t, pay_t = player_tree_xy(drw.word_a, True)
        pbx_t, pby_t = player_tree_xy(drw.word_b, False)

        # ------------------------------------------------------------------
        # Upper 1D Number Line Axis (drawn in 2x SSAA for razor edges!)
        # ------------------------------------------------------------------
        if axis_grow > 0.01:
            mid_ax = 0.5 * (self.axis_x0 + self.axis_x1)
            half_ax = 0.5 * (self.axis_x1 - self.axis_x0) + 54.0
            lx0 = (mid_ax - half_ax * axis_grow) * S
            lx1 = (mid_ax + half_ax * axis_grow) * S
            ay = self.axis_y * S
            ax_col = scale_rgb(GRAY_LIGHT, 0.92 * intro_a)
            sd.line([(lx0, ay), (lx1, ay)], fill=ax_col, width=int(2.6 * S))
            if axis_grow > 0.85:
                ac = scale_rgb(ax_col, clamp((axis_grow - 0.85) / 0.15))
                ah = 7.0 * S
                sd.polygon([(lx0 - 9 * S, ay), (lx0 + 4 * S, ay - ah), (lx0 + 4 * S, ay + ah)], fill=ac)
                sd.polygon([(lx1 + 9 * S, ay), (lx1 - 4 * S, ay - ah), (lx1 - 4 * S, ay + ah)], fill=ac)

            for xi in range(self.xmin, self.xmax + 1):
                px = self.ax_x(xi) * S
                if lx0 + 12 * S <= px <= lx1 - 12 * S:
                    is_zero = (xi == 0)
                    th = (13.0 if is_zero else 8.5) * S
                    tcol = scale_rgb(WHITE if is_zero else GRAY_LIGHT, intro_a)
                    sd.line([(px, ay - th), (px, ay + th)], fill=tcol, width=int((2.8 if is_zero else 1.8) * S))

            # Subtle hollow origin-start circles on axis at x = -1 and x = +1
            if people_a > 0.1:
                for sx_val, scol in [(-1, BLUE_C), (1, YELLOW_D)]:
                    spx = self.ax_x(sx_val) * S
                    rr = 5.5 * S
                    sd.ellipse([spx - rr, ay - rr, spx + rr, ay + rr],
                               fill=BLACK, outline=scale_rgb(scol, 0.65 * people_a), width=int(1.8 * S))

        # Quiet flat horizontal separator rule between axis and tree
        if tree_a > 0.01:
            rc = scale_rgb(GRAY_RULE, tree_a)
            sd.line([(120 * S, 326 * S), (1800 * S, 326 * S)], fill=rc, width=max(1, S))

        # Expanding flat green circle on 1D axis when A and B meet! (Zero blur/sparkles)
        xa_w = self.interp_world_x(run.path_a, sim_t)
        xb_w = self.interp_world_x(run.path_b, sim_t)
        dist_now = abs(xb_w - xa_w)

        if has_met:
            dt = wall_t - tl.t_meet
            mpx = self.ax_x(run.meet_pos) * S
            mpy = (self.axis_y - 34.0) * S
            for off, max_r in [(0.0, 96.0), (0.28, 78.0)]:
                u = (dt - off) / 1.25
                if 0.0 < u < 1.0:
                    rr = (16.0 + ease_out_cubic(u) * max_r) * S
                    rc = scale_rgb(GREEN_C, (1.0 - u) ** 1.55)
                    sd.ellipse([mpx - rr, mpy - rr, mpx + rr, mpy + rr],
                               outline=rc, width=max(2, int((2.8 - 1.2 * u) * S)))

        # Crisp flat bracket showing distance d above walkers (no box!)
        if people_a > 0.35 and not has_met:
            ba = clamp((people_a - 0.35) / 0.65)
            pxa_s = self.ax_x(xa_w) * S
            pxb_s = self.ax_x(xb_w) * S
            lx, rx = min(pxa_s, pxb_s), max(pxa_s, pxb_s)
            if rx - lx > 40 * S:
                by = 104.0 * S
                if dist_now > 2.35:
                    bcol = RED_C
                elif dist_now < 1.65:
                    bcol = GREEN_C
                elif sim_t >= 1.0 and drw.dir_a == drw.dir_b and same_so_far:
                    bcol = PURPLE_C
                else:
                    bcol = GRAY_LIGHT
                bc = scale_rgb(bcol, 0.88 * ba)
                mx = 0.5 * (lx + rx)
                gap_h = 34.0 * S
                # Left tick & bar
                sd.line([(lx, by + 11 * S), (lx, by), (max(lx, mx - gap_h), by)], fill=bc, width=int(1.8 * S))
                # Right bar & tick
                sd.line([(min(rx, mx + gap_h), by), (rx, by), (rx, by + 11 * S)], fill=bc, width=int(1.8 * S))

        # Downsample 2x SSAA vector layer to crisp 1920x1080
        im = ss_im.resize((W, H), Image.Resampling.BILINEAR)
        dr = ImageDraw.Draw(im)

        # ------------------------------------------------------------------
        # Crisp Native FreeType Serif Typography & Flat Person Silhouettes
        # ------------------------------------------------------------------

        # Tree labels (column headers, edge conditional probabilities, node pos numbers)
        if tree_a > 0.01:
            f_col = self.fonts.get("serif_i", 21)
            f_col_n = self.fonts.get("serif", 21)
            for td in range(t_vis_lo, t_vis_hi + 1):
                if not tree.is_static and td > steps_in_blk:
                    continue
                gx = tx(td)
                if 36 <= gx <= W - 36:
                    is_cur_col = (td == k_done)
                    hcol = scale_rgb(WHITE if is_cur_col else GRAY_MID, tree_a)
                    t_global = blk_start + td
                    dr.text((gx, self.tree_top - 22), f"t = {t_global}", font=f_col if not is_cur_col else f_col_n,
                            fill=hcol, anchor="mm")

            # Edge conditional probability labels
            f_edge_b = self.fonts.get("serif_b", 15)
            f_edge_r = self.fonts.get("serif", 15)
            f_edge_s = self.fonts.get("serif", 13)
            for e in tree.edges:
                if e.depth < t_vis_lo or e.depth - 1 > t_vis_hi:
                    continue
                pn = tree.nodes[e.parent]
                cn = tree.nodes[e.child]
                x0, y0 = tx(pn.depth), ty(pn.y)
                x1, y1 = tx(cn.depth), ty(cn.y)
                if max(x0, x1) < 15 or min(x0, x1) > W - 15:
                    continue

                in_a = (e.child in taken_a_edges) or (e.child == active_a_edge)
                in_b = (e.child in taken_b_edges) or (e.child == active_b_edge)
                is_next_cand = (e.depth == next_step_d and (e.parent == pref_a_cur or e.parent == pref_b_cur))
                future_reach = (e.depth > k_floor and (e.child.startswith(pref_a_cur) or e.child.startswith(pref_b_cur)))

                if in_a or in_b:
                    dim = 0.96
                elif is_next_cand:
                    dim = 1.0 if in_pause else 0.86
                elif future_reach:
                    dim = 0.68 if not cn.is_stub else 0.56
                else:
                    dim = 0.30

                letter = "F" if e.step == "+" else "B"
                base_col = BLUE_C if e.step == "+" else GOLD_C
                if e.is_forced:
                    lbl = f"100% {letter}"
                    lcol = scale_rgb(BLUE_C if e.depth == 1 else GRAY_LIGHT, dim * tree_a)
                    mx, my = bezier_point(x0, y0, x1, y1, 0.50)
                    y_off_f = -31 if (not tree.is_static) else -20
                    dr.text((mx, my + y_off_f), lbl, font=f_edge_s if e.depth >= 2 else f_edge_b,
                            fill=lcol, anchor="mb")
                else:
                    pct_val = 100.0 * e.cond_p
                    lbl = f"{pct_val:.1f}% {letter}"
                    lcol = scale_rgb(base_col, dim * tree_a)
                    going_up = (y1 < y0)  # in screen coords, smaller y is UP!
                    u_pos = 0.54 if (tree.is_static and e.depth == 6) else 0.50
                    lx, ly = bezier_point(x0, y0, x1, y1, u_pos)
                    # Gentle horizontal nudge on steep opening F curves (matches decision_tree.png!)
                    if e.child in ("++", "+-+"):
                        lx -= 28.0
                        ly -= 10.0
                        anc = "mb"
                    elif e.child in ("+-", "+--", "+---"):
                        lx -= 14.0
                        ly += 19.0
                        anc = "mt"
                    elif abs(y1 - y0) < 6.0:
                        # Straight spine edge: place label clearly outside twin dots & opposite its sibling
                        sib_char = "-" if e.step == "+" else "+"
                        sib_up = (sib_char == "+")
                        ly += 31.0 if sib_up else -31.0
                        anc = "mt" if sib_up else "mb"
                    else:
                        ly += (-19.0 if going_up else 19.0)
                        anc = "mb" if going_up else "mt"

                    font_use = f_edge_b if (is_next_cand or e.cond_p >= 0.45) else f_edge_r
                    # Tiny pure-black backdrop behind text so a crossing line never muddies digits
                    bb = dr.textbbox((lx, ly), lbl, font=font_use, anchor=anc)
                    dr.rectangle([bb[0] - 3, bb[1] - 1, bb[2] + 3, bb[3] + 1], fill=BLACK)
                    dr.text((lx, ly), lbl, font=font_use, fill=lcol, anchor=anc)

            # Node relative-position numbers inside circles & "..." after stubs
            f_nd = self.fonts.get("serif_b", 14)
            f_nd_s = self.fonts.get("serif", 13)
            f_dots = self.fonts.get("serif", 16)
            vis_a_nodes = {drw.word_a[:j] for j in range(k_done + 1)}
            vis_b_nodes = {drw.word_b[:j] for j in range(k_done + 1)}
            for k, nd in tree.nodes.items():
                if nd.depth < t_vis_lo or nd.depth > t_vis_hi:
                    continue
                nx, ny = tx(nd.depth), ty(nd.y)
                if nx < 10 or nx > W - 10:
                    continue
                if nd.is_stub:
                    reach = (nd.depth > k_floor and (k.startswith(pref_a_cur) or k.startswith(pref_b_cur)))
                    dcol = scale_rgb(GRAY_MID, (0.58 if reach else 0.22) * tree_a)
                    dr.text((nx + 16, ny - 2), "···", font=f_dots, fill=dcol, anchor="lm")
                    continue
                on_ab = (k in vis_a_nodes) or (k in vis_b_nodes)
                reach = (nd.depth >= k_floor and (k.startswith(pref_a_cur) or k.startswith(pref_b_cur)))
                pstr = "0" if nd.local_pos == 0 else (f"+{nd.local_pos}" if nd.local_pos > 0 else f"−{abs(nd.local_pos)}")
                tcol = scale_rgb(WHITE if (on_ab or nd.is_choice) else GRAY_LIGHT,
                                 (0.98 if on_ab else (0.78 if reach else 0.32)) * tree_a)
                dr.text((nx, ny), pstr, font=f_nd if (on_ab or nd.is_choice) else f_nd_s, fill=tcol, anchor="mm")

            # Crisp 4x supersampled live player dots A & B composited ON TOP of edges & labels
            if people_a > 0.05:
                da_a = tree_a * people_a
                f_dot = self.fonts.get("serif_b", 13)
                for px_d, py_d, dsp, dch in [(pax_t, pay_t, self.dot_a, "A"), (pbx_t, pby_t, self.dot_b, "B")]:
                    dm = dsp.getchannel("A")
                    if da_a < 0.996:
                        dm = dm.point(lambda v: int(v * da_a))
                    im.paste(dsp, (int(round(px_d - dsp.width * 0.5)), int(round(py_d - dsp.height * 0.5))), mask=dm)
                    dr.text((px_d, py_d), dch, font=f_dot, fill=BLACK, anchor="mm")

            # Quiet edge-fade on left/right ONLY inside the tree region when camera is panning
            if not tree.is_static:
                arr_all = np.array(im, dtype=np.float32)
                y_sl0, y_sl1 = int(self.tree_top - 42), int(self.tree_bot + 30)
                arr_all[y_sl0:y_sl1, :, :] *= self.horiz_mask
                im = Image.fromarray(np.clip(arr_all, 0, 255).astype(np.uint8), mode="RGB")
                dr = ImageDraw.Draw(im)

            # Minimal unboxed legend at top of tree band (y = 358)
            ly_leg = 358
            dr.text((120, ly_leg), "Decision Tree", font=self.fonts.get("serif_b", 22),
                    fill=scale_rgb(WHITE, 0.90 * tree_a), anchor="lm")
            dr.text((266, ly_leg + 1), "(circle = steps from own start)",
                    font=self.fonts.get("serif_i", 16), fill=scale_rgb(GRAY_MID, 0.88 * tree_a), anchor="lm")

            # Inline legend right: F, B, forced
            lx_f = 1320
            dr.line([(lx_f, ly_leg), (lx_f + 32, ly_leg)], fill=scale_rgb(BLUE_C, tree_a), width=3)
            dr.text((lx_f + 42, ly_leg), "F  (forward, +1)", font=self.fonts.get("serif", 17),
                    fill=scale_rgb(BLUE_C, tree_a), anchor="lm")
            lx_b = 1508
            dr.line([(lx_b, ly_leg), (lx_b + 32, ly_leg)], fill=scale_rgb(GOLD_C, tree_a), width=3)
            dr.text((lx_b + 42, ly_leg), "B  (back, −1)", font=self.fonts.get("serif", 17),
                    fill=scale_rgb(GOLD_C, tree_a), anchor="lm")
            lx_d = 1676
            for d_off in (0, 12, 24):
                dr.line([(lx_d + d_off, ly_leg), (lx_d + d_off + 7, ly_leg)],
                        fill=scale_rgb(GRAY_LIGHT, 0.88 * tree_a), width=2)
            dr.text((lx_d + 40, ly_leg), "forced", font=self.fonts.get("serif", 17),
                    fill=scale_rgb(GRAY_LIGHT, 0.88 * tree_a), anchor="lm")

            # Static t=6 leaf shares on far right for short runs (matches decision_tree.png!)
            if tree.is_static:
                x_sh = tx(6) + 32
                for k, nd in tree.nodes.items():
                    if nd.depth == 6:
                        fb = k.replace("+", "F").replace("-", "B")
                        on_leaf = k.startswith(pref_a_cur) or k.startswith(pref_b_cur)
                        sc = scale_rgb(GRAY_LIGHT if on_leaf else GRAY_MID, (0.78 if on_leaf else 0.25) * tree_a)
                        dr.text((x_sh, ty(nd.y)), f"{fb}  ({100*nd.marg_p:4.1f}%)",
                                font=self.fonts.get("mono", 12), fill=sc, anchor="lm")

        # Axis integer tick labels
        if axis_grow > 0.01:
            mid_ax = 0.5 * (self.axis_x0 + self.axis_x1)
            half_ax = 0.5 * (self.axis_x1 - self.axis_x0) + 54.0
            lx0, lx1 = mid_ax - half_ax * axis_grow, mid_ax + half_ax * axis_grow
            for xi in range(self.xmin, self.xmax + 1):
                px = self.ax_x(xi)
                if lx0 + 14 <= px <= lx1 - 14:
                    is_zero = (xi == 0)
                    lbl = "0" if is_zero else (f"+{xi}" if xi > 0 else f"−{abs(xi)}")
                    dr.text((px, self.axis_y + 32), lbl,
                            font=self.fonts.get("serif_b" if is_zero else "serif", 22 if is_zero else 20),
                            fill=scale_rgb(WHITE if is_zero else GRAY_LIGHT, intro_a), anchor="mm")

        # Quiet top-row labels (t = ... on left, private Forward orientation key on right — zero boxes!)
        if intro_a > 0.01:
            t_lbl = f"t = {T}" if has_met else f"t = {int(math.floor(sim_t + 1e-6))}"
            dr.text((120, 58), t_lbl, font=self.fonts.get("serif_b", 30),
                    fill=scale_rgb(GREEN_C if has_met else WHITE, intro_a), anchor="lm")

            # Tiny clean private-forward legend using crisp drawn vector arrows
            dr.text((1556, 58), "A: F", font=self.fonts.get("serif_i", 20),
                    fill=scale_rgb(BLUE_C, 0.90 * intro_a), anchor="lm")
            draw_arrow_icon(dr, 1618, 58, drw.dir_a, scale_rgb(BLUE_C, 0.90 * intro_a), length=22, head=6.5, width=2)

            dr.text((1672, 58), "B: F", font=self.fonts.get("serif_i", 20),
                    fill=scale_rgb(YELLOW_D, 0.90 * intro_a), anchor="lm")
            draw_arrow_icon(dr, 1734, 58, drw.dir_b, scale_rgb(YELLOW_D, 0.90 * intro_a), length=22, head=6.5, width=2)

        # Flat minimalist person silhouettes on the axis
        if people_a > 0.01:
            pxa = self.ax_x(xa_w)
            pxb = self.ax_x(xb_w)
            if has_met:
                sep = 20.0 * smooth((wall_t - tl.t_meet) / 0.32)
                dxa, dxb = pxa - sep, pxb + sep
            else:
                dxa, dxb = pxa, pxb

            for wx, sprite, name, col, path_ref, init_d in [
                (dxa, self.person_a, "A", BLUE_C, run.path_a, drw.dir_a),
                (dxb, self.person_b, "B", YELLOW_D, run.path_b, drw.dir_b),
            ]:
                # Tiny graceful walking bob while gliding between integers
                bob = 0.0
                if not has_met and k_frac > 1e-4:
                    bob = -3.0 * math.sin(math.pi * k_frac)
                ix = int(round(wx - sprite.width * 0.5))
                iy = int(round(self.axis_y - sprite.height - 6 + bob))
                mask = sprite.getchannel("A")
                if people_a < 0.996:
                    mask = mask.point(lambda v: int(v * people_a))
                im.paste(sprite, (ix, iy), mask=mask)
                dr.text((wx, iy - 14), name, font=self.fonts.get("serif_b", 22),
                        fill=scale_rgb(col, people_a), anchor="mm")

                # Small flat direction chevron while stepping
                if not has_met and k_frac > 1e-4 and active_step >= 1:
                    sdir = 1 if path_ref[active_step] > path_ref[active_step - 1] else -1
                    cx_a = wx + sdir * (sprite.width * 0.5 + 14)
                    cy_a = iy + sprite.height * 0.52
                    draw_arrow_icon(dr, cx_a, cy_a, sdir, scale_rgb(col, 0.85 * people_a), length=16, head=6, width=2)

        # Plain unboxed distance label inside the bracket break (or quiet green "meet" label)
        if people_a > 0.35 and not has_met:
            ba = clamp((people_a - 0.35) / 0.65)
            mx = 0.5 * (self.ax_x(xa_w) + self.ax_x(xb_w))
            if abs(self.ax_x(xb_w) - self.ax_x(xa_w)) > 40:
                if dist_now > 2.35:
                    bcol = RED_C
                elif dist_now < 1.65:
                    bcol = GREEN_C
                elif sim_t >= 1.0 and drw.dir_a == drw.dir_b and same_so_far:
                    bcol = PURPLE_C
                else:
                    bcol = GRAY_LIGHT
                d_str = f"d = {int(round(dist_now))}" if abs(dist_now - round(dist_now)) < 0.08 else f"d = {dist_now:.1f}"
                dr.text((mx, 103), d_str, font=self.fonts.get("serif_i", 21),
                        fill=scale_rgb(bcol, 0.95 * ba), anchor="mm")
        elif has_met:
            ma = smooth((wall_t - tl.t_meet) / 0.40)
            mpx = self.ax_x(run.meet_pos)
            x_str = "0" if run.meet_pos == 0 else (f"+{run.meet_pos}" if run.meet_pos > 0 else f"−{abs(run.meet_pos)}")
            dr.text((mpx, 102), f"meet at  x = {x_str},  t = {T}",
                    font=self.fonts.get("serif_i", 24), fill=scale_rgb(GREEN_C, ma), anchor="mm")

        # Gentle fade to black at end
        if master_a < 0.996:
            arr = np.array(im, dtype=np.float32) * master_a
            return np.clip(arr, 0, 255).astype(np.uint8).tobytes()
        return im.tobytes()


# ---------------------------------------------------------------------------
# FFmpeg Pipeline & CLI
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
            "ffmpeg not found and imageio-ffmpeg is not installed. Run: pip install imageio-ffmpeg"
        ) from exc


def render_video(
    strategy_path: str,
    seed: int,
    output_path: str,
    fps: int = 30,
    crf: int = 18,
    with_audio: bool = True,
    preview_dir: Optional[str] = None,
) -> RunResult:
    run = simulate_run(strategy_path, seed)
    tl = build_timeline(run)
    renderer = MinimalistRenderer(run, tl)
    d0 = run.draws[0]
    print(
        f"[Sim] seed={seed}  T={run.meet_time}  meet_x={run.meet_pos:+d}  "
        f"ori=({d0.dir_a:+d},{d0.dir_b:+d})  dur={tl.total_dur:.2f}s"
    )

    if preview_dir is not None:
        os.makedirs(preview_dir, exist_ok=True)
        pts = [
            ("01_start", 1.7),
            ("02_early", tl.step_move_ends[min(1, run.meet_time - 1)] + 0.10),
            ("03_mid", tl.step_starts[run.meet_time // 2] + 0.25),
            ("04_final_glide", tl.step_starts[-1] + 0.55 * (tl.step_move_ends[-1] - tl.step_starts[-1])),
            ("05_meet", tl.t_meet + 0.25),
        ]
        # Add first split step if run diverges before the end
        for k in range(1, run.meet_time):
            if run.dists[k] > run.dists[k - 1]:
                pts.append((f"03b_split_t{k}", tl.step_starts[k - 1] + 0.65 * (tl.step_move_ends[k - 1] - tl.step_starts[k - 1])))
                break
        for tag, wt in sorted(pts, key=lambda x: x[1]):
            raw = renderer.render_frame_rgb(wt)
            out_png = os.path.join(preview_dir, f"seed{seed}_{tag}.png")
            Image.frombytes("RGB", (renderer.W, renderer.H), raw).save(out_png)
            print(f"  preview -> {out_png}  (wall_t={wt:.2f}s)")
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
            proc.stdin.write(renderer.render_frame_rgb(fi / fps))
            if (fi + 1) % max(1, n_frames // 8) == 0 or fi + 1 == n_frames:
                el = time.time() - t0
                rate = (fi + 1) / max(el, 1e-6)
                eta = (n_frames - fi - 1) / max(rate, 1e-6)
                print(f"  [{fi+1:4d}/{n_frames}]  {100*(fi+1)/n_frames:5.1f}%  {rate:5.1f} fps  ETA {eta:4.1f}s", flush=True)
        proc.stdin.close()
        rc = proc.wait()
        if rc != 0:
            raise RuntimeError(f"ffmpeg exited with code {rc}")
        mb = os.path.getsize(output_path) / (1024 * 1024)
        print(f"[Done] {output_path}  ({mb:.2f} MB, {n_frames} frames @ {fps} fps, {time.time()-t0:.1f}s)")
    finally:
        if wav_tmp and os.path.exists(wav_tmp):
            os.remove(wav_tmp)

    return run


def find_seeds_in_range(strategy_path: str, lo: int, hi: int, max_scan: int = 50_000, top: int = 10) -> None:
    _, blocks, cum, total, L, _ = load_strategy(strategy_path)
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
            dc = sum(1 for i in range(1, len(dists) - 1) if dists[i] != dists[i - 1])
            hits.append((dc, max(dists), t, s))
    hits.sort(reverse=True)
    print(f"Found {len(hits)} seeds with {lo} <= T <= {hi} in [0, {max_scan}):")
    for dc, md, t, s in hits[:top]:
        print(f"  seed={s:6d}   T={t:2d}   max_d={md}   distance_changes={dc}")


def render_decision_tree_image(
    strategy_path: str,
    output_path: str = DEFAULT_TREE_IMAGE,
    width: int = 1920,
    height: int = 760,
    depth: int = 6,
) -> None:
    """Render a standalone PNG of only the decision tree, styled identically to the video."""
    _, blocks, _, total, L, pref_w = load_strategy(strategy_path)
    d_show = min(depth, L)
    has_cont = (L > d_show)
    tree = build_block_tree(blocks[0], blocks[0], d_show, pref_w, total, L)
    fonts = FontPack()
    teal_c = (92, 208, 179)  # #5CD0B3 renewal end-of-block node

    W, H, S = width, height, 4  # 4x supersampled vector pass for razor-sharp PNG curves
    tree_x0 = 86.0 if has_cont else 100.0
    tree_x1 = (W - 436.0) if has_cont else (W - 200.0)
    tree_top = 128.0
    tree_bot = H - 46.0
    tree_mid_y = 0.5 * (tree_top + tree_bot)
    tree_h = tree_bot - tree_top

    t_left = -0.14
    t_span = d_show + (0.24 if has_cont else 0.30)
    cam_y = tree.y_full_center
    y_span = tree.y_full_span
    px_per_t = (tree_x1 - tree_x0) / t_span
    px_per_y = tree_h / y_span

    def tx(d: float) -> float:
        return tree_x0 + (d - t_left) * px_per_t

    def ty(y_world: float) -> float:
        return tree_mid_y - (y_world - cam_y) * px_per_y

    x_sh = tx(d_show) + 26.0
    x_fan0 = x_sh + 122.0
    x_end = W - 118.0
    y_end = tree_mid_y
    r_end = 21.0

    ss_im = Image.new("RGB", (W * S, H * S), BLACK)
    sd = ImageDraw.Draw(ss_im)

    # Subtle vertical dotted column hairlines
    col_grid = scale_rgb(GRAY_DIM, 0.72)
    grid_xs = [tx(td) for td in range(0, d_show + 1)]
    if has_cont:
        grid_xs.append(x_end)
    for gx_px in grid_xs:
        gx = gx_px * S
        yy = int(tree_top * S)
        y_end_g = int(tree_bot * S)
        while yy < y_end_g:
            sd.line([(gx, yy), (gx, min(yy + 5 * S, y_end_g))], fill=col_grid, width=max(1, S // 2))
            yy += 13 * S

    # Edges (same Bezier geometry, colors, and dashed forced style as video)
    for e in tree.edges:
        pn = tree.nodes[e.parent]
        cn = tree.nodes[e.child]
        x0, y0 = tx(pn.depth) * S, ty(pn.y) * S
        x1, y1 = tx(cn.depth) * S, ty(cn.y) * S
        base_col = BLUE_C if e.step == "+" else GOLD_C
        dim = 0.76 if (e.is_forced and e.depth >= 2) else 0.90
        col = scale_rgb(base_col, dim)
        lw = max(2, int(round((1.70 + 2.45 * math.sqrt(max(e.marg_p, 0.02))) * S)))
        pts = bezier_sample(x0, y0, x1, y1, n=48)
        if e.is_forced and e.depth >= 2:
            draw_dashed_polyline(sd, pts, col, width=lw, dash_len=11.0 * S, gap_len=7.5 * S)
        else:
            sd.line(pts, fill=col, width=lw, joint="curve")

    # Continuation dotted Bezier fan from t = d_show leaves into t = L end-of-block node
    if has_cont:
        fan_col = scale_rgb(GRAY_MID, 0.56)
        dot_step = 7.2 * S
        dot_r = 1.05 * S
        for nd in tree.nodes.values():
            if nd.depth == d_show:
                pts_f = bezier_sample(
                    x_fan0 * S, ty(nd.y) * S,
                    (x_end - r_end - 3.0) * S, y_end * S,
                    n=80, tension=0.44,
                )
                cum_s = [0.0]
                for i_p in range(1, len(pts_f)):
                    cum_s.append(cum_s[-1] + math.hypot(pts_f[i_p][0] - pts_f[i_p - 1][0],
                                                        pts_f[i_p][1] - pts_f[i_p - 1][1]))
                total_s = cum_s[-1]
                n_dots = max(2, int(total_s / dot_step))
                idx = 0
                for j_d in range(n_dots + 1):
                    target = j_d * (total_s / n_dots)
                    while idx + 1 < len(cum_s) - 1 and cum_s[idx + 1] < target:
                        idx += 1
                    seg_len = cum_s[idx + 1] - cum_s[idx]
                    u_s = (target - cum_s[idx]) / seg_len if seg_len > 1e-6 else 0.0
                    dx = pts_f[idx][0] + (pts_f[idx + 1][0] - pts_f[idx][0]) * u_s
                    dy = pts_f[idx][1] + (pts_f[idx + 1][1] - pts_f[idx][1]) * u_s
                    sd.ellipse([dx - dot_r, dy - dot_r, dx + dot_r, dy + dot_r], fill=fan_col)
        sd.ellipse(
            [(x_end - r_end) * S, (y_end - r_end) * S, (x_end + r_end) * S, (y_end + r_end) * S],
            fill=BLACK, outline=teal_c, width=max(2, int(round(2.4 * S))),
        )

    # Node circles (pure black fill, crisp flat ring)
    for nd in tree.nodes.values():
        nx, ny = tx(nd.depth) * S, ty(nd.y) * S
        r = (16.5 if (nd.is_choice or nd.depth <= 1) else 14.0) * S
        ring_c = WHITE if (nd.is_choice or nd.depth <= 1) else scale_rgb(GRAY_LIGHT, 0.88)
        rw = int((2.2 if (nd.is_choice or nd.depth <= 1) else 1.7) * S)
        sd.ellipse([nx - r, ny - r, nx + r, ny + r], fill=BLACK, outline=ring_c, width=max(2, rw))

    im = ss_im.resize((W, H), Image.Resampling.LANCZOS)
    dr = ImageDraw.Draw(im)

    # Column headers (t = 0 .. t = 6, plus t = L continuation column)
    f_col = fonts.get("serif_i", 21)
    for td in range(0, d_show + 1):
        dr.text((tx(td), tree_top - 22), f"t = {td}", font=f_col, fill=GRAY_LIGHT, anchor="mm")
    if has_cont:
        dr.text((x_end, tree_top - 22), f"t = {L}", font=f_col, fill=GRAY_LIGHT, anchor="mm")

    # Edge conditional probability labels
    f_edge_b = fonts.get("serif_b", 15)
    f_edge_r = fonts.get("serif", 15)
    f_edge_s = fonts.get("serif", 13)
    for e in tree.edges:
        pn = tree.nodes[e.parent]
        cn = tree.nodes[e.child]
        x0, y0 = tx(pn.depth), ty(pn.y)
        x1, y1 = tx(cn.depth), ty(cn.y)
        letter = "F" if e.step == "+" else "B"
        base_col = BLUE_C if e.step == "+" else GOLD_C
        if e.is_forced:
            lbl = f"100% {letter}"
            lcol = BLUE_C if e.depth == 1 else scale_rgb(GRAY_LIGHT, 0.88)
            mx, my = bezier_point(x0, y0, x1, y1, 0.50)
            y_off = -19 if e.depth < d_show else -14
            dr.text((mx, my + y_off), lbl, font=f_edge_s if e.depth >= 2 else f_edge_b,
                    fill=lcol, anchor="mb")
        else:
            lbl = f"{100.0 * e.cond_p:.1f}% {letter}"
            lcol = scale_rgb(base_col, 0.96)
            going_up = (y1 < y0)
            u_pos = 0.54 if e.depth == d_show else 0.50
            lx, ly = bezier_point(x0, y0, x1, y1, u_pos)
            if e.child in ("++", "+-+"):
                lx -= 28.0
                ly -= 10.0
                anc = "mb"
            elif e.child == "+--++":
                lx -= 16.0
                ly -= 12.0
                anc = "mb"
            elif e.child in ("+-", "+--", "+---"):
                lx -= 14.0
                ly += 19.0
                anc = "mt"
            else:
                ly += (-17.0 if going_up else 17.0)
                anc = "mb" if going_up else "mt"
            font_use = f_edge_b if e.cond_p >= 0.45 else f_edge_r
            bb = dr.textbbox((lx, ly), lbl, font=font_use, anchor=anc)
            dr.rectangle([bb[0] - 3, bb[1] - 1, bb[2] + 3, bb[3] + 1], fill=BLACK)
            dr.text((lx, ly), lbl, font=font_use, fill=lcol, anchor=anc)

    # Relative step numbers inside circles
    f_nd = fonts.get("serif_b", 14)
    f_nd_s = fonts.get("serif", 13)
    for nd in tree.nodes.values():
        pstr = "0" if nd.local_pos == 0 else (f"+{nd.local_pos}" if nd.local_pos > 0 else f"−{abs(nd.local_pos)}")
        bright = nd.is_choice or nd.depth <= 1
        tcol = WHITE if bright else scale_rgb(GRAY_LIGHT, 0.92)
        dr.text((tx(nd.depth), ty(nd.y)), pstr, font=f_nd if bright else f_nd_s, fill=tcol, anchor="mm")

    # Right-side t = d_show leaf path & probability shares (exact match to static video view)
    f_mono = fonts.get("mono", 12)
    for k, nd in tree.nodes.items():
        if nd.depth == d_show:
            fb = k.replace("+", "F").replace("-", "B")
            dr.text((x_sh, ty(nd.y)), f"{fb}  ({100.0 * nd.marg_p:4.1f}%)",
                    font=f_mono, fill=scale_rgb(GRAY_LIGHT, 0.85), anchor="lm")

    # Continuation annotations over the fan and on/below the t = L end node
    if has_cont:
        x_mid_fan = 0.5 * (x_fan0 + (x_end - r_end)) - 2.0
        f_fan_top = fonts.get("serif", 14)
        f_fan_sub = fonts.get("serif", 12)
        top_txt = f"{len(blocks):,} walks"

        # Build "(c_d -> c_{d+1} -> c_{d+2} -> ...)" using crisp vector arrows (no missing glyphs)
        c_depths = [d for d in (d_show, d_show + 1, d_show + 2) if d <= L]
        tokens = [str(sum(1 for k in pref_w if len(k) == d)) for d in c_depths]
        arr_w = 13.0
        gap_a = 3.0
        parts_sub = ["(" + tokens[0]] + tokens[1:] + ["···)"]
        tok_ws = [dr.textbbox((0, 0), t, font=f_fan_sub)[2] - dr.textbbox((0, 0), t, font=f_fan_sub)[0]
                  for t in parts_sub]
        sub_total_w = sum(tok_ws) + (len(parts_sub) - 1) * (arr_w + 2.0 * gap_a)

        top_bb = dr.textbbox((x_mid_fan, y_end - 9), top_txt, font=f_fan_top, anchor="mm")
        pad_x, pad_y = 6.0, 5.0
        bx0 = min(top_bb[0], x_mid_fan - 0.5 * sub_total_w) - pad_x
        bx1 = max(top_bb[2], x_mid_fan + 0.5 * sub_total_w) + pad_x
        dr.rectangle([bx0, y_end - 22 - pad_y, bx1, y_end + 17 + pad_y], fill=BLACK)

        dr.text((x_mid_fan, y_end - 10), top_txt, font=f_fan_top,
                fill=scale_rgb(GRAY_LIGHT, 0.94), anchor="mm")
        cx_sub = x_mid_fan - 0.5 * sub_total_w
        cy_sub = y_end + 10.0
        sub_col = scale_rgb(GRAY_LIGHT, 0.84)
        for i_t, (tok, tw) in enumerate(zip(parts_sub, tok_ws)):
            dr.text((cx_sub, cy_sub), tok, font=f_fan_sub, fill=sub_col, anchor="lm")
            cx_sub += tw
            if i_t < len(parts_sub) - 1:
                draw_arrow_icon(dr, cx_sub + gap_a + 0.5 * arr_w, cy_sub + 0.5, +1,
                                sub_col, length=arr_w - 2.0, head=3.6, width=1)
                cx_sub += arr_w + 2.0 * gap_a

        end_positions = {b.count("+") - b.count("-") for b in blocks}
        f_counts = {b.count("+") for b in blocks}
        if len(end_positions) == 1:
            ep = next(iter(end_positions))
            ep_str = "0" if ep == 0 else (f"+{ep}" if ep > 0 else f"−{abs(ep)}")
            dr.text((x_end, y_end), ep_str, font=fonts.get("serif_b", 16), fill=teal_c, anchor="mm")
        else:
            dr.text((x_end, y_end), "···", font=fonts.get("serif_b", 16), fill=teal_c, anchor="mm")
        if len(f_counts) == 1:
            fc = next(iter(f_counts))
            bc = L - fc
            f_end_sub = fonts.get("serif", 13)
            end_col = scale_rgb(teal_c, 0.92)
            dr.text((x_end, y_end + r_end + 15), "every walk", font=f_end_sub, fill=end_col, anchor="mm")
            dr.text((x_end, y_end + r_end + 32), f"{fc} F, {bc} B", font=f_end_sub, fill=end_col, anchor="mm")

    # Minimal unboxed header & inline legend (exact match to video)
    ly_leg = 54
    lx_title = 96 if has_cont else 120
    dr.text((lx_title, ly_leg), "Decision Tree", font=fonts.get("serif_b", 22),
            fill=scale_rgb(WHITE, 0.94), anchor="lm")
    dr.text((lx_title + 146, ly_leg + 1), "(circle = steps from own start)",
            font=fonts.get("serif_i", 16), fill=scale_rgb(GRAY_MID, 0.90), anchor="lm")

    lx_f = 1344 if has_cont else 1320
    dr.line([(lx_f, ly_leg), (lx_f + 32, ly_leg)], fill=BLUE_C, width=3)
    dr.text((lx_f + 42, ly_leg), "F  (forward, +1)", font=fonts.get("serif", 17),
            fill=BLUE_C, anchor="lm")
    lx_b = lx_f + 188
    dr.line([(lx_b, ly_leg), (lx_b + 32, ly_leg)], fill=GOLD_C, width=3)
    dr.text((lx_b + 42, ly_leg), "B  (back, −1)", font=fonts.get("serif", 17),
            fill=GOLD_C, anchor="lm")
    lx_d = lx_b + 168
    for d_off in (0, 12, 24):
        dr.line([(lx_d + d_off, ly_leg), (lx_d + d_off + 7, ly_leg)],
                fill=scale_rgb(GRAY_LIGHT, 0.90), width=2)
    dr.text((lx_d + 40, ly_leg), "forced", font=fonts.get("serif", 17),
            fill=scale_rgb(GRAY_LIGHT, 0.90), anchor="lm")

    out_dir = os.path.dirname(os.path.abspath(output_path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    im.save(output_path, format="PNG", optimize=True)
    kb = os.path.getsize(output_path) / 1024.0
    print(f"[Done] {output_path}  ({W}x{H}, {kb:.1f} KB)")


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Minimalist 3Blue1Brown-style rendezvous video generator.")
    p.add_argument("--strategy", default=DEFAULT_STRATEGY, help="Path to strategy_*.txt file.")
    p.add_argument("--both", action="store_true",
                   help="Render both reference videos: typical (seed=42, T=4) and unlucky (seed=1103925, T=21).")
    p.add_argument("--tree-image", nargs="?", const=DEFAULT_TREE_IMAGE, default=None, metavar="PATH",
                   help="Render a standalone PNG of only the decision tree (default: decision_tree.png).")
    p.add_argument("--seed", type=int, default=42, help="Random seed for single-video mode.")
    p.add_argument("--output", "-o", default=None, help="Output .mp4 path for single-video mode.")
    p.add_argument("--output-dir", default=DEFAULT_VIDEO_DIR, help="Output directory for --both mode.")
    p.add_argument("--fps", type=int, default=30, help="Frames per second (default: 30).")
    p.add_argument("--crf", type=int, default=18, help="H.264 CRF quality (default: 18).")
    p.add_argument("--no-audio", action="store_true", help="Disable synthesized audio cues.")
    p.add_argument("--preview-dir", default=None, help="Save keyframe PNG previews instead of MP4.")
    p.add_argument("--find-range", nargs=2, type=int, metavar=("MIN_T", "MAX_T"),
                   help="Scan seeds and list runs with meeting time in [MIN_T, MAX_T].")
    p.add_argument("--max-scan", type=int, default=50_000, help="Max seeds scanned for --find-range.")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    if args.find_range is not None:
        find_seeds_in_range(args.strategy, args.find_range[0], args.find_range[1], max_scan=args.max_scan)
        return

    if args.tree_image is not None:
        render_decision_tree_image(args.strategy, args.tree_image)
        if not args.both and args.output is None and args.preview_dir is None:
            return

    if args.both:
        os.makedirs(args.output_dir, exist_ok=True)
        render_video(
            strategy_path=args.strategy,
            seed=42,
            output_path=os.path.join(args.output_dir, "rendezvous_typical_seed42_t4.mp4"),
            fps=args.fps, crf=args.crf, with_audio=not args.no_audio,
            preview_dir=os.path.join(args.preview_dir, "typical") if args.preview_dir else None,
        )
        render_video(
            strategy_path=args.strategy,
            seed=1103925,
            output_path=os.path.join(args.output_dir, "rendezvous_unlucky_seed1103925_t21.mp4"),
            fps=args.fps, crf=args.crf, with_audio=not args.no_audio,
            preview_dir=os.path.join(args.preview_dir, "unlucky") if args.preview_dir else None,
        )
        return

    out = args.output
    if out is None:
        peek = simulate_run(args.strategy, args.seed)
        os.makedirs(args.output_dir, exist_ok=True)
        out = os.path.join(args.output_dir, f"rendezvous_seed{args.seed}_t{peek.meet_time}.mp4")

    render_video(
        strategy_path=args.strategy,
        seed=args.seed,
        output_path=out,
        fps=args.fps, crf=args.crf, with_audio=not args.no_audio,
        preview_dir=args.preview_dir,
    )


if __name__ == "__main__":
    main()
