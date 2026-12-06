#!/usr/bin/env python3
"""
3Blue1Brown (Manim-inspired) Style 720p Video Renderer for the Practical 28-Cell
Monopoly Endgame (10x Smaller Rents: $20-$200, M = $4,000, 625,632 States).

Visual Design:
- Pure Manim black canvas (#000000) with authentic 3B1B palette:
  BLUE_C (#58C4DD), GOLD_C (#F0AC5F), TEAL_C (#5CD0B3), RED_C (#FC6255), YELLOW (#FFFF00).
- Computer Modern (LaTeX mathtext) typography.
- Luminous circular 28-cell ring with radial rent bars and live glowing probability fan arcs
  showing the exact 1-die vs 2-dice landing distribution around the circle.
- Minimalist conserved-wealth tug-of-war bar ($m_0 + m_1 = $4,000) and glowing V*(s) curve.
- 4 cinematic chapters with smoothstep easing and crossfades.
"""

from __future__ import annotations

import math
import random
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

sys.path.insert(0, "artifacts/file_generation/ttl=63d/output")
from real_world_28cell_10x_solver import (
    REAL_WORLD_28_CELLS_10X,
    OWNERS_28,
    RAW_RENTS_28,
    SCALED_PENS_28,
    GCD_UNIT,
)

# Authentic 3Blue1Brown / Manim palette
BG_BLACK = "#000000"
BLUE_C   = "#58C4DD"
BLUE_D   = "#29ABCA"
BLUE_E   = "#1C758A"
GOLD_C   = "#F0AC5F"
GOLD_D   = "#E1A158"
GOLD_E   = "#C78D46"
TEAL_C   = "#5CD0B3"
RED_C    = "#FC6255"
YELLOW_C = "#FFFF00"
WHITE    = "#ECECEC"
GREY_B   = "#BBBBBB"
GREY_D   = "#444444"
GREY_E   = "#222222"

# Global Computer Modern / Manim typography
plt.rcParams.update({
    "mathtext.fontset": "cm",
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Caladea", "serif"],
    "figure.facecolor": BG_BLACK,
    "axes.facecolor": BG_BLACK,
    "savefig.facecolor": BG_BLACK,
})

DICE_1_PROBS = [(r, 1.0 / 6.0) for r in range(1, 7)]
DICE_2_PROBS = [(r, w / 36.0) for r, w in zip(range(2, 13), [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1])]


def smoothstep(t: float) -> float:
    t = max(0.0, min(1.0, t))
    return t * t * (3.0 - 2.0 * t)


def ring_angle(cell_idx: float) -> float:
    """Clockwise angle starting from top (pi/2) for cell 0 (GO)."""
    return math.pi / 2.0 - 2.0 * math.pi * (cell_idx / 28.0)


def ring_xy(cell_idx: float, radius: float = 1.0) -> Tuple[float, float]:
    a = ring_angle(cell_idx)
    return radius * math.cos(a), radius * math.sin(a)


def pick_practical_game(V0, V1, Q0_1, Q0_2, Q1_1, Q1_2, pol0, pol1) -> List[Dict]:
    M = 400
    best_trace = None
    best_len = 10**9
    for gseed in range(1, 2500):
        rng = random.Random(gseed)
        p0, p1, m0, t = 0, 0, 200, 0
        trace: List[Dict] = []
        used_d1, used_d2 = 0, 0
        for turn_num in range(1, 165):
            if t == 0:
                d = int(pol0[p0, p1, m0 - 1])
                v_curr = float(V0[p0, p1, m0 - 1])
                q1, q2 = float(Q0_1[p0, p1, m0 - 1]), float(Q0_2[p0, p1, m0 - 1])
            else:
                d = int(pol1[p0, p1, m0 - 1])
                v_curr = float(V1[p0, p1, m0 - 1])
                q1, q2 = float(Q1_1[p0, p1, m0 - 1]), float(Q1_2[p0, p1, m0 - 1])
            if d == 1:
                used_d1 += 1
                rolls = (rng.randint(1, 6),)
            else:
                used_d2 += 1
                rolls = (rng.randint(1, 6), rng.randint(1, 6))
            step = sum(rolls)
            prev_p0, prev_p1, prev_m0 = p0, p1, m0
            rent_paid, winner = 0, None
            if t == 0:
                np0 = (p0 + step) % 28
                landed = np0
                if OWNERS_28[np0] == 1 and RAW_RENTS_28[np0] > 0:
                    rent_paid = RAW_RENTS_28[np0]
                    cp = SCALED_PENS_28[np0]
                    if m0 <= cp:
                        nm0, winner = 0, 1
                    else:
                        nm0 = m0 - cp
                else:
                    nm0 = m0
                np1, nt = p1, 1
            else:
                np1 = (p1 + step) % 28
                landed = np1
                m1 = M - m0
                if OWNERS_28[np1] == 0 and RAW_RENTS_28[np1] > 0:
                    rent_paid = RAW_RENTS_28[np1]
                    cp = SCALED_PENS_28[np1]
                    if m1 <= cp:
                        nm0, winner = M, 0
                    else:
                        nm0 = m0 + cp
                else:
                    nm0 = m0
                np0, nt = p0, 0
            v_next = 1.0 if winner == 0 else (0.0 if winner == 1 else float(V0[np0, np1, nm0 - 1] if nt == 0 else V1[np0, np1, nm0 - 1]))
            trace.append({
                "turn_num": turn_num, "active": t,
                "prev_p0": prev_p0, "prev_p1": prev_p1, "prev_m0": prev_m0 * GCD_UNIT,
                "next_p0": np0, "next_p1": np1, "next_m0": nm0 * GCD_UNIT,
                "dice": d, "rolls": rolls, "step": step, "landed": landed,
                "rent_paid": rent_paid, "winner": winner,
                "v_before": v_curr, "v_after": v_next, "q1": q1, "q2": q2,
            })
            p0, p1, m0, t = np0, np1, nm0, nt
            if winner is not None:
                break
        if trace[-1]["winner"] is not None and 70 <= len(trace) <= 135:
            if used_d1 >= 25 and used_d2 >= 25 and len(trace) < best_len:
                best_len = len(trace)
                best_trace = trace
    assert best_trace is not None
    return best_trace


def draw_title_scene(out_path: Path, t: float) -> None:
    """Scene 1: 3B1B minimalist black title & Bellman equation reveal."""
    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor=BG_BLACK)
    ax = fig.add_axes([0, 0, 1, 1], facecolor=BG_BLACK)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    ax.axis("off")

    a_title = smoothstep(t / 0.28)
    a_sub   = smoothstep((t - 0.18) / 0.25)
    a_eq    = smoothstep((t - 0.36) / 0.28)
    a_meta  = smoothstep((t - 0.56) / 0.25)
    fade_out = 1.0 - smoothstep((t - 0.85) / 0.15)

    # Subtle glowing horizontal rule
    w = 9.0 * smoothstep(t / 0.35)
    ax.plot([8 - w/2, 8 + w/2], [5.72, 5.72], color=BLUE_C, lw=1.4, alpha=0.65 * fade_out)

    ax.text(8.0, 6.45, "Optimal Dice in Monopoly", ha="center", va="center",
            color=WHITE, fontsize=34, alpha=a_title * fade_out)
    ax.text(8.0, 5.22, "Solving a 625,632-State Stochastic Game", ha="center", va="center",
            color=BLUE_C, fontsize=18.5, alpha=a_sub * fade_out)

    ax.text(8.0, 3.65,
            r"$V^*(s) \;=\; \max / \min_{d \in \{1,\,2\}} \;\mathbb{E}_{r \sim d}\!\left[\,V^*(s')\,\right]$",
            ha="center", va="center", color=GOLD_C, fontsize=27, alpha=a_eq * fade_out)

    ax.text(8.0, 2.05,
            r"$N = 28\text{ cells},\quad m_0 + m_1 = \$4{,}000,\quad \text{rents } \$20\text{–}\$200 \;\Longrightarrow\; |S| = 2 N^2 (M - 1) = 625{,}632$",
            ha="center", va="center", color=GREY_B, fontsize=14.5, alpha=a_meta * fade_out)

    fig.savefig(out_path, dpi=100, facecolor=BG_BLACK)
    plt.close(fig)


def draw_board_ring(
    ax,
    p0_cell: float,
    p1_cell: float,
    reveal: float = 1.0,
    fan_from: int = -1,
    fan_dice: int = 0,
    fan_alpha: float = 0.0,
    landed_cell: int = -1,
    rent_hit: bool = False,
    pulse: float = 0.0,
) -> None:
    """Draw the luminous 3B1B circular 28-cell Monopoly ring."""
    ax.set_xlim(-1.58, 1.58)
    ax.set_ylim(-1.58, 1.58)
    ax.set_aspect("equal")
    ax.axis("off")

    R_base = 1.04
    # Subtle outer & inner guide circles
    theta = np.linspace(0, 2 * math.pi * reveal, 240)
    ax.plot(R_base * np.cos(theta), R_base * np.sin(theta), color=GREY_D, lw=1.2, alpha=0.7, zorder=1)
    ax.plot(0.95 * np.cos(theta), 0.95 * np.sin(theta), color=GREY_E, lw=0.9, alpha=0.8, zorder=1)

    n_show = int(math.ceil(28 * reveal))
    for i in range(n_show):
        a = ring_angle(i)
        rent = RAW_RENTS_28[i]
        own = OWNERS_28[i]
        col = GREY_D if rent == 0 else (BLUE_C if own == 0 else GOLD_C)

        # Radial bar proportional to rent ($20 -> 0.04, $200 -> 0.34)
        bar_len = 0.035 if rent == 0 else (0.05 + 0.31 * (rent / 200.0))
        r0 = R_base + 0.02
        r1 = r0 + bar_len

        # Glow layer + sharp core stroke
        if rent > 0:
            ax.plot([r0 * math.cos(a), r1 * math.cos(a)],
                    [r0 * math.sin(a), r1 * math.sin(a)],
                    color=col, lw=8.5, solid_capstyle="round", alpha=0.16, zorder=2)
        ax.plot([r0 * math.cos(a), r1 * math.cos(a)],
                [r0 * math.sin(a), r1 * math.sin(a)],
                color=col, lw=3.8 if rent > 0 else 2.2, solid_capstyle="round", alpha=0.92, zorder=3)

        # Node dot on ring
        dot_c = WHITE if i == landed_cell else col
        ax.scatter([R_base * math.cos(a)], [R_base * math.sin(a)],
                   s=44 if i == landed_cell else 22, color=dot_c, zorder=4)

        # Landmark labels for key cells (corners + Boardwalk)
        if i in (0, 7, 15, 23, 27):
            lbl_map = {0: "GO", 7: "Visit", 15: "Parking", 23: "Safe", 27: "Boardwalk\n$200"}
            rl = r1 + (0.14 if i != 27 else 0.15)
            ax.text(rl * math.cos(a), rl * math.sin(a), lbl_map[i],
                    ha="center", va="center",
                    color=GOLD_C if i == 27 else GREY_B, fontsize=8.2, zorder=4)

    # Glowing probability fan arcs (the signature 3B1B visual!)
    if fan_from >= 0 and fan_alpha > 0.01:
        probs = DICE_1_PROBS if fan_dice == 1 else DICE_2_PROBS
        fan_col = BLUE_C if fan_dice == 1 else GOLD_C
        x_src, y_src = ring_xy(fan_from, R_base - 0.06)
        for step, pr in probs:
            dst = (fan_from + step) % 28
            x_dst, y_dst = ring_xy(dst, R_base - 0.06)
            # Quadratic Bezier curve curving gently inward toward center
            mx, my = 0.55 * (x_src + x_dst) * 0.52, 0.55 * (y_src + y_dst) * 0.52
            ts = np.linspace(0, 1, 24)
            bx = (1 - ts) ** 2 * x_src + 2 * (1 - ts) * ts * mx + ts ** 2 * x_dst
            by = (1 - ts) ** 2 * y_src + 2 * (1 - ts) * ts * my + ts ** 2 * y_dst
            lw_arc = 1.0 + 18.0 * pr
            ax.plot(bx, by, color=fan_col, lw=lw_arc * 2.2, alpha=0.14 * fan_alpha, zorder=2)
            ax.plot(bx, by, color=fan_col, lw=lw_arc, alpha=0.72 * fan_alpha, zorder=3)

    # Landing pulse ripple
    if landed_cell >= 0 and pulse > 0.0:
        lx, ly = ring_xy(landed_cell, R_base)
        pcol = RED_C if rent_hit else TEAL_C
        rad = 0.06 + 0.14 * pulse
        ring_p = patches.Circle((lx, ly), rad, fill=False, edgecolor=pcol,
                                lw=2.4 * (1.0 - 0.6 * pulse), alpha=max(0.0, 1.0 - pulse), zorder=5)
        ax.add_patch(ring_p)

    # Player orbs with soft Manim glow
    if reveal >= 0.99:
        px0, py0 = ring_xy(p0_cell, R_base - 0.08)
        px1, py1 = ring_xy(p1_cell, R_base - 0.08)
        if math.hypot(px0 - px1, py0 - py1) < 0.12:
            px0, py0 = ring_xy(p0_cell, R_base - 0.05)
            px1, py1 = ring_xy(p1_cell, R_base - 0.15)
        for (px, py, col, lbl) in [(px0, py0, BLUE_C, r"$P_0$"), (px1, py1, GOLD_C, r"$P_1$")]:
            ax.scatter([px], [py], s=420, color=col, alpha=0.22, zorder=6)
            ax.scatter([px], [py], s=180, color=col, edgecolor=WHITE, linewidth=1.4, zorder=7)
            ax.text(px, py, lbl, ha="center", va="center", color=BG_BLACK, fontsize=8.5, fontweight="bold", zorder=8)


def draw_intro_board_scene(out_path: Path, t: float) -> None:
    """Scene 2: Circular 28-cell ring builds itself and previews the 1-die vs 2-dice fan."""
    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor=BG_BLACK)
    ax_b = fig.add_axes([0.04, 0.06, 0.54, 0.88], facecolor=BG_BLACK)
    ax_r = fig.add_axes([0.60, 0.06, 0.37, 0.88], facecolor=BG_BLACK)
    ax_r.set_xlim(0, 10)
    ax_r.set_ylim(0, 10)
    ax_r.axis("off")

    reveal = smoothstep(t / 0.42)
    show_d1 = smoothstep((t - 0.42) / 0.15) * (1.0 - smoothstep((t - 0.68) / 0.10))
    show_d2 = smoothstep((t - 0.70) / 0.15)

    fan_d = 1 if show_d1 >= show_d2 else 2
    fan_a = max(show_d1, show_d2)
    draw_board_ring(ax_b, 0.0, 0.0, reveal=reveal, fan_from=0 if fan_a > 0.01 else -1,
                    fan_dice=fan_d, fan_alpha=fan_a)

    # Center text inside ring
    ax_b.text(0, 0.12, r"$28\text{ Cells}$", ha="center", va="center",
              color=WHITE, fontsize=18, alpha=smoothstep(t / 0.35))
    ax_b.text(0, -0.14, r"$\text{Radial height} \propto \text{Rent}$", ha="center", va="center",
              color=GREY_B, fontsize=11.5, alpha=smoothstep((t - 0.15) / 0.30))

    # Right explanatory text
    ax_r.text(0.2, 8.2, "The Only Choice Each Turn", color=WHITE, fontsize=19,
              alpha=smoothstep((t - 0.1) / 0.25))
    ax_r.plot([0.2, 8.8], [7.75, 7.75], color=GREY_D, lw=1.0, alpha=0.8)

    ax_r.text(0.2, 6.7, r"$\bullet\;\; 1\text{ Die:}\;\; r \in \{1,\dots,6\}\;\;(\text{uniform } \frac{1}{6})$",
              color=BLUE_C, fontsize=14.5, alpha=smoothstep((t - 0.35) / 0.18))
    ax_r.text(0.2, 5.7, r"$\bullet\;\; 2\text{ Dice:}\;\; r \in \{2,\dots,12\}\;\;(\text{triangular})$",
              color=GOLD_C, fontsize=14.5, alpha=smoothstep((t - 0.62) / 0.18))

    ax_r.text(0.2, 4.15, "By switching between 1 and 2 dice,\nplayers steer around opponent rent clusters\nand bend their win probability over 100+ turns.",
              color=GREY_B, fontsize=12.5, linespacing=1.55, alpha=smoothstep((t - 0.72) / 0.20))

    ax_r.text(0.2, 2.05, r"$\blacksquare\; P_0\text{ properties (15 cells)}$",
              color=BLUE_C, fontsize=12.5, alpha=reveal)
    ax_r.text(0.2, 1.35, r"$\blacksquare\; P_1\text{ properties (13 cells)}$",
              color=GOLD_C, fontsize=12.5, alpha=reveal)

    fig.savefig(out_path, dpi=100, facecolor=BG_BLACK)
    plt.close(fig)


def draw_game_frame(
    out_path: Path,
    p0_cell: float,
    p1_cell: float,
    m0_dollars: int,
    v_history: List[float],
    tr: Dict,
    phase: str,
    pulse: float,
    total_turns: int,
) -> None:
    """Scene 3: Live 3B1B optimal-vs-optimal gameplay with probability fan & glowing V*(s)."""
    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor=BG_BLACK)
    ax_b = fig.add_axes([0.02, 0.04, 0.54, 0.90], facecolor=BG_BLACK)
    ax_top = fig.add_axes([0.58, 0.56, 0.39, 0.36], facecolor=BG_BLACK)
    ax_bot = fig.add_axes([0.59, 0.10, 0.37, 0.40], facecolor=BG_BLACK)

    act = tr["active"]
    d = tr["dice"]
    fan_from = tr["prev_p0"] if act == 0 else tr["prev_p1"]
    fan_alpha = 0.88 if phase == "move" else 0.28
    landed = tr["landed"] if phase in ("land", "victory") else -1
    rent_hit = tr["rent_paid"] > 0

    draw_board_ring(
        ax_b, p0_cell, p1_cell, reveal=1.0,
        fan_from=fan_from, fan_dice=d, fan_alpha=fan_alpha,
        landed_cell=landed, rent_hit=rent_hit, pulse=pulse,
    )

    # Center of ring: clean 3B1B turn readout
    act_col = BLUE_C if act == 0 else GOLD_C
    d_col = BLUE_C if d == 1 else GOLD_C
    ax_b.text(0.0, 0.36, f"Turn {tr['turn_num']}", ha="center", va="center",
              color=GREY_B, fontsize=12.5, zorder=5)
    ax_b.text(0.0, 0.14, r"$P_0$ chooses" if act == 0 else r"$P_1$ chooses",
              ha="center", va="center", color=act_col, fontsize=14.5, zorder=5)
    ax_b.text(0.0, -0.10, "1 DIE" if d == 1 else "2 DICE",
              ha="center", va="center", color=d_col, fontsize=22, fontweight="bold", zorder=5)

    rolls = tr["rolls"]
    roll_txt = f"roll: {rolls[0]}" if len(rolls) == 1 else f"roll: {rolls[0]} + {rolls[1]} = {sum(rolls)}"
    ax_b.text(0.0, -0.34, roll_txt, ha="center", va="center", color=WHITE, fontsize=12.5, zorder=5)

    if phase in ("land", "victory"):
        cname = REAL_WORLD_28_CELLS_10X[tr["landed"]][0]
        if tr["winner"] is not None:
            wtxt = r"$P_0\text{ WINS!}$" if tr["winner"] == 0 else r"$P_1\text{ WINS!}$"
            ax_b.text(0.0, -0.57, f"{cname}  (-${tr['rent_paid']})\n", ha="center", va="center",
                      color=RED_C, fontsize=10.5, zorder=5)
            ax_b.text(0.0, -0.66, wtxt, ha="center", va="center",
                      color=YELLOW_C, fontsize=15, fontweight="bold", zorder=5)
        elif tr["rent_paid"] > 0:
            ax_b.text(0.0, -0.57, f"{cname}  (-${tr['rent_paid']})", ha="center", va="center",
                      color=RED_C, fontsize=11.0, zorder=5)
        else:
            ax_b.text(0.0, -0.57, f"{cname}  (safe)", ha="center", va="center",
                      color=TEAL_C, fontsize=10.5, zorder=5)

    # --- Top-Right: Conserved Cash Tug-of-War Bar + Bellman Q1 vs Q2 ---
    ax_top.set_xlim(0, 10)
    ax_top.set_ylim(0, 6)
    ax_top.axis("off")

    ax_top.text(0.0, 5.55, r"$\text{Conserved Cash: } m_0 + m_1 = \$4{,}000$",
                color=WHITE, fontsize=13.5)

    frac0 = m0_dollars / 4000.0
    bar_w = 9.4
    # Tug-of-war split bar
    ax_top.add_patch(patches.Rectangle((0.0, 4.35), bar_w * frac0, 0.62, facecolor=BLUE_C, edgecolor="none", alpha=0.92))
    ax_top.add_patch(patches.Rectangle((bar_w * frac0, 4.35), bar_w * (1.0 - frac0), 0.62, facecolor=GOLD_C, edgecolor="none", alpha=0.92))
    ax_top.plot([bar_w * 0.5, bar_w * 0.5], [4.25, 5.07], color=WHITE, lw=1.0, ls=":", alpha=0.6)
    ax_top.text(0.0, 3.85, rf"$P_0:\; \${m0_dollars:,}$", color=BLUE_C, fontsize=13.5, ha="left")
    ax_top.text(bar_w, 3.85, rf"$P_1:\; \${4000 - m0_dollars:,}$", color=GOLD_C, fontsize=13.5, ha="right")

    # Bellman Q1 vs Q2 comparison
    q1, q2 = tr["q1"], tr["q2"]
    w1, w2 = (q1, q2) if act == 0 else (1.0 - q1, 1.0 - q2)
    ax_top.text(0.0, 2.75, r"$\text{Bellman Decision } Q(s, d)$", color=GREY_B, fontsize=12.0)

    c1_hl = TEAL_C if d == 1 else GREY_D
    c2_hl = TEAL_C if d == 2 else GREY_D
    ax_top.text(0.0, 1.85, r"$d = 1$", color=BLUE_C if d == 1 else GREY_B, fontsize=12.5, va="center")
    ax_top.add_patch(patches.Rectangle((1.3, 1.62), 6.2 * w1, 0.44, facecolor=c1_hl, alpha=0.88))
    ax_top.text(1.3 + 6.2 * w1 + 0.18, 1.84, f"{100*w1:.2f}%", color=WHITE if d == 1 else GREY_B, fontsize=11.5, va="center")

    ax_top.text(0.0, 0.90, r"$d = 2$", color=GOLD_C if d == 2 else GREY_B, fontsize=12.5, va="center")
    ax_top.add_patch(patches.Rectangle((1.3, 0.67), 6.2 * w2, 0.44, facecolor=c2_hl, alpha=0.88))
    ax_top.text(1.3 + 6.2 * w2 + 0.18, 0.89, f"{100*w2:.2f}%", color=WHITE if d == 2 else GREY_B, fontsize=11.5, va="center")

    # --- Bottom-Right: Minimalist 3B1B Glowing V*(s) Trajectory ---
    xs = np.arange(len(v_history))
    ys = np.array(v_history) * 100.0
    # Glow + crisp line
    ax_bot.plot(xs, ys, color=BLUE_C, lw=6.0, alpha=0.18)
    ax_bot.plot(xs, ys, color=BLUE_C, lw=2.2, alpha=0.95)
    ax_bot.axhline(50.0, color=GREY_D, ls="--", lw=1.0)
    ax_bot.scatter([xs[-1]], [ys[-1]], s=110, color=YELLOW_C, alpha=0.25, zorder=4)
    ax_bot.scatter([xs[-1]], [ys[-1]], s=40, color=YELLOW_C, zorder=5)

    ax_bot.set_xlim(0, max(total_turns, len(v_history) + 2))
    ax_bot.set_ylim(-2, 105)
    ax_bot.set_xlabel("Turn", color=GREY_B, fontsize=11)
    ax_bot.set_ylabel(r"$V^*(s)$  (%)", color=GREY_B, fontsize=11)
    ax_bot.set_title(rf"$P_0\text{{ Optimal Win Probability}} = {ys[-1]:.1f}\%$",
                     color=WHITE, fontsize=13.5, pad=10)
    ax_bot.tick_params(colors=GREY_B, labelsize=9.5)
    ax_bot.spines["top"].set_visible(False)
    ax_bot.spines["right"].set_visible(False)
    ax_bot.spines["left"].set_color(GREY_D)
    ax_bot.spines["bottom"].set_color(GREY_D)
    ax_bot.grid(color=GREY_E, lw=0.7)

    fig.savefig(out_path, dpi=100, facecolor=BG_BLACK)
    plt.close(fig)


def draw_outro_scene(out_path: Path, t: float) -> None:
    """Scene 4: 3B1B closing insight card showing the +93% optimal-dice advantage."""
    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor=BG_BLACK)
    ax = fig.add_axes([0, 0, 1, 1], facecolor=BG_BLACK)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    ax.axis("off")

    a1 = smoothstep(t / 0.25)
    a2 = smoothstep((t - 0.18) / 0.30)
    a3 = smoothstep((t - 0.42) / 0.25)

    ax.text(8.0, 7.75, "Why Optimal Dice-Switching Dominates", ha="center", va="center",
            color=WHITE, fontsize=27, alpha=a1)
    ax.text(8.0, 6.95, r"$\text{28-Cell Practical Board (Rents } \$20\text{–}\$200,\; 5{,}000\text{ Monte Carlo Games)}$",
            ha="center", va="center", color=GREY_B, fontsize=14, alpha=a1)

    bars_data = [
        ("Always 1 Die vs. Optimal", 0.0008, RED_C, 5.45),
        ("Always 2 Dice vs. Optimal", 0.0010, RED_C, 4.30),
        ("Optimal vs. Optimal", 0.9368, TEAL_C, 3.15),
        ("Optimal vs. Always 1 / 2", 0.9995, BLUE_C, 2.00),
    ]
    for lbl, val, col, y in bars_data:
        ax.text(5.1, y, lbl, ha="right", va="center", color=WHITE, fontsize=14.5, alpha=a2)
        bw = max(0.08, 7.6 * val * a2)
        ax.add_patch(patches.Rectangle((5.4, y - 0.26), bw, 0.52, facecolor=col, alpha=0.88 * a2))
        ax.text(5.4 + bw + 0.25, y, f"{100*val:.2f}%", ha="left", va="center",
                color=col, fontsize=14.5, fontweight="bold", alpha=a2)

    ax.text(8.0, 0.85,
            r"$\text{Switching optimally between 1 and 2 dice yields a } +93\text{ percentage-point swing.}$",
            ha="center", va="center", color=GOLD_C, fontsize=16, alpha=a3)

    fig.savefig(out_path, dpi=100, facecolor=BG_BLACK)
    plt.close(fig)


def main() -> None:
    cache = np.load("artifacts/file_generation/ttl=63d/intermediate/monopoly_28cell_10x_solution.npz")
    V0, V1 = cache["V0"], cache["V1"]
    Q0_1, Q0_2, Q1_1, Q1_2 = cache["Q0_1"], cache["Q0_2"], cache["Q1_1"], cache["Q1_2"]
    pol0, pol1 = cache["pol0"], cache["pol1"]

    trace = pick_practical_game(V0, V1, Q0_1, Q0_2, Q1_1, Q1_2, pol0, pol1)
    n_turns = len(trace)
    print(f"Rendering 3Blue1Brown-style video for {n_turns}-turn optimal match...")

    frames_dir = Path("artifacts/file_generation/ttl=63d/intermediate/video_frames_3b1b")
    if frames_dir.exists():
        shutil.rmtree(frames_dir)
    frames_dir.mkdir(parents=True, exist_ok=True)

    fidx = 0

    # Scene 1: Title & Bellman Equation (96 frames = 4.0s)
    for k in range(96):
        draw_title_scene(frames_dir / f"frame_{fidx:05d}.png", k / 95.0)
        fidx += 1

    # Scene 2: Circular Ring Reveal & Probability Fan Preview (108 frames = 4.5s)
    for k in range(108):
        draw_intro_board_scene(frames_dir / f"frame_{fidx:05d}.png", k / 107.0)
        fidx += 1

    # Scene 3: Full 122-Turn Optimal Match (~740 frames = ~31s)
    v_hist = [trace[0]["v_before"]]
    for idx_t, tr in enumerate(trace):
        is_hi = (idx_t < 3) or (idx_t >= n_turns - 4)
        move_f = 8 if is_hi else 3
        land_f = 12 if is_hi else 3
        if tr["winner"] is not None:
            land_f = 42

        for f in range(1, move_f + 1):
            frac = smoothstep(f / move_f)
            if tr["active"] == 0:
                cp0 = (tr["prev_p0"] + frac * tr["step"]) % 28.0
                cp1 = float(tr["prev_p1"])
            else:
                cp0 = float(tr["prev_p0"])
                cp1 = (tr["prev_p1"] + frac * tr["step"]) % 28.0
            draw_game_frame(frames_dir / f"frame_{fidx:05d}.png", cp0, cp1,
                            tr["prev_m0"], v_hist, tr, "move", 0.0, n_turns + 2)
            fidx += 1

        v_hist = v_hist + [tr["v_after"]]
        ph = "victory" if tr["winner"] is not None else "land"
        for f in range(land_f):
            pulse = min(1.0, (f + 1) / min(10, land_f))
            draw_game_frame(frames_dir / f"frame_{fidx:05d}.png",
                            float(tr["next_p0"]), float(tr["next_p1"]),
                            tr["next_m0"], v_hist, tr, ph, pulse, n_turns + 2)
            fidx += 1

    # Scene 4: Outro Insight Card (120 frames = 5.0s)
    for k in range(120):
        draw_outro_scene(frames_dir / f"frame_{fidx:05d}.png", k / 119.0)
        fidx += 1

    out_mp4 = Path("artifacts/file_generation/ttl=63d/output/real_world_28cell_3b1b_style.mp4")
    cmd = [
        "ffmpeg", "-y", "-framerate", "24",
        "-i", str(frames_dir / "frame_%05d.png"),
        "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "19",
        "-movflags", "+faststart", str(out_mp4),
    ]
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    print(f"Encoded {fidx} frames ({fidx/24:.1f}s) -> {out_mp4} ({out_mp4.stat().st_size/1024:.1f} KB)")


if __name__ == "__main__":
    main()
