#!/usr/bin/env python3
"""
3Blue1Brown-Style Mathematical Animation:
Finding a Random Particle on [-25, 25] with 3 Searchers (Shifted Binomial(50, 1/2))

Illustrates Grand Theorem A (Exact N-to-2 Envelope Reduction):
  For any N >= 2 searchers on the 1D line without remote communication,
  the clamped 2-agent envelope L(t) = min(0, min_i y_i(t)), R(t) = max(0, max_i y_i(t))
  with Agent 3 staying at cell 0 dominates every 3-agent strategy pointwise.

Computes the exact optimal separated-ray schedule on [-25, 25] for Binomial(50, 1/2),
visualizes the N-to-2 envelope collapse on a spacetime diagram, and simulates all 3
searchers in real time (1920x1080, 30 fps, H.264 MP4).
"""

import math
import os
import subprocess
from fractions import Fraction
from math import comb
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle, Polygon

# ---------------------------------------------------------------------------
# 1. Exact Optimal Solver on [-25, 25] for Binomial(50, 1/2)
# ---------------------------------------------------------------------------

N_GRID = 25
TARGET_X = -12  # Illustrative target cell on the left ray (found in Round 5)


def solve_symmetric_dp(n: int, probs: dict[int, Fraction]):
    """Exact O(n^2) backward DP for symmetric distributions on [-n, n]."""
    Q = [sum(p for x, p in probs.items() if abs(x) > d) for d in range(n + 1)]
    V = [Fraction(0)] * (n + 1)
    nxt = [n] * (n + 1)
    for d in range(n - 1, -1, -1):
        best = None
        best_p = n
        for p in range(d + 1, n + 1):
            cand = 2 * p * Q[d] + V[p]
            if best is None or cand < best:
                best = cand
                best_p = p
        V[d] = best
        nxt[d] = best_p
    peaks = []
    d = 0
    while d < n:
        p = nxt[d]
        peaks.append(p)
        d = p
    return V[0], peaks


probs_frac = {k: Fraction(comb(2 * N_GRID, k + N_GRID), 2 ** (2 * N_GRID))
              for k in range(-N_GRID, N_GRID + 1)}
probs_float = {k: float(v) for k, v in probs_frac.items()}
opt_exp_frac, opt_peaks = solve_symmetric_dp(N_GRID, probs_frac)
opt_exp = float(opt_exp_frac)
e_abs = sum(float(p) * abs(k) for k, p in probs_frac.items())
wireless_lb = 2.0 * e_abs


def build_3person_episode(peaks: list[int], target: int):
    """Build exact trajectories for optimal 3-person strategy:
       Agent 1 (Blue):  L(t) <= 0  (left ray)
       Agent 2 (Red):   R(t) >= 0  (right ray)
       Agent 3 (Teal):  y_3(t) = 0 (anchor at origin, optimal by N-to-2 theorem)
    """
    x1, x2, x3 = [0], [0], [0]
    exp_l, exp_r = [0], [0]
    round_idx = [0]
    sync_times = []
    t_find = None
    t_finish = None

    cur_l, cur_r = 0, 0
    for r_i, p in enumerate(peaks, start=1):
        for step in range(1, p + 1):
            nx1, nx2, nx3 = -step, step, 0
            x1.append(nx1)
            x2.append(nx2)
            x3.append(nx3)
            cur_l = min(cur_l, nx1)
            cur_r = max(cur_r, nx2)
            exp_l.append(cur_l)
            exp_r.append(cur_r)
            round_idx.append(r_i)
            if t_find is None and (nx1 == target or nx2 == target):
                t_find = len(x1) - 1
        for step in range(p - 1, -1, -1):
            nx1, nx2, nx3 = -step, step, 0
            x1.append(nx1)
            x2.append(nx2)
            x3.append(nx3)
            exp_l.append(cur_l)
            exp_r.append(cur_r)
            round_idx.append(r_i)
        t_now = len(x1) - 1
        sync_times.append((t_now, p, r_i))
        if t_find is not None:
            t_finish = t_now
            break

    return (
        np.array(x1, dtype=float),
        np.array(x2, dtype=float),
        np.array(x3, dtype=float),
        np.array(exp_l, dtype=int),
        np.array(exp_r, dtype=int),
        np.array(round_idx, dtype=int),
        sync_times,
        t_find,
        t_finish,
    )


X1, X2, X3, EXP_L, EXP_R, ROUND_IDX, SYNC_TIMES, T_FIND, T_FINISH = build_3person_episode(
    opt_peaks, TARGET_X
)

# Find the start time of the discovery round
FIND_ROUND = int(ROUND_IDX[T_FIND])
T_FIND_ROUND_START = int(np.where(ROUND_IDX == FIND_ROUND)[0][0]) - 1

print(f"Optimal peaks (N=3 -> N=2): {opt_peaks}")
print(f"E[T*_3] = E[T*_2] = {opt_exp:.4f}, Wireless LB = {wireless_lb:.4f}")
print(f"Target {TARGET_X}: round {FIND_ROUND}, round_start={T_FIND_ROUND_START}, "
      f"found at t={T_FIND}, all 3 at origin at t={T_FINISH}")

# Build an illustrative naive 3-agent crisscrossing profile for Act 2 (Envelope Theorem visual)
def build_demo_3agents():
    """Three ParityTraj agents that cross sides, plus their exact clamped envelope (L, R)."""
    # Length 20 each, all ParityTraj
    s1 = [-1]*4 + [1]*4 + [1]*3 + [-1]*3 + [-1]*3 + [1]*3      # goes -4, 0, +3, 0, -3, 0
    s2 = [1]*5 + [-1]*5 + [-1]*2 + [1]*2 + [1]*3 + [-1]*3      # goes +5, 0, -2, 0, +3, 0
    s3 = [-1]*2 + [1]*2 + [1]*6 + [-1]*6 + [-1]*2 + [1]*2      # goes -2, 0, +6, 0, -2, 0
    t_arr = np.arange(21)
    y1 = np.concatenate([[0], np.cumsum(s1)])
    y2 = np.concatenate([[0], np.cumsum(s2)])
    y3 = np.concatenate([[0], np.cumsum(s3)])
    env_L = np.minimum(0, np.minimum(y1, np.minimum(y2, y3)))
    env_R = np.maximum(0, np.maximum(y1, np.maximum(y2, y3)))
    return t_arr, y1, y2, y3, env_L, env_R


DEMO_T, DEMO_Y1, DEMO_Y2, DEMO_Y3, DEMO_L, DEMO_R = build_demo_3agents()

# ---------------------------------------------------------------------------
# 2. 3Blue1Brown Palette & Easing Utilities
# ---------------------------------------------------------------------------

BG = "#000000"
PANEL_BG = "#0B0F17"
GRID_COL = "#1B2332"
TEXT_WHITE = "#ECEFF4"
TEXT_MUTED = "#8B949E"
BLUE_3B1B = "#58C4DD"      # Agent 1 (Left Envelope)
RED_3B1B = "#FC6255"       # Agent 2 (Right Envelope)
TEAL_3B1B = "#5CD0B3"      # Agent 3 (Origin Anchor / 3rd Searcher)
GOLD_3B1B = "#F4D03F"      # Particle / Discovery / Theorem Highlight
YELLOW_BRIGHT = "#FFFF55"
GREEN_3B1B = "#83C167"     # Explored / Complete
PURPLE_3B1B = "#9A72AC"    # Binomial distribution bars

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "text.color": TEXT_WHITE,
    "axes.edgecolor": GRID_COL,
})


def clamp01(u: float) -> float:
    return max(0.0, min(1.0, u))


def smoothstep(u: float) -> float:
    u = clamp01(u)
    return u * u * (3.0 - 2.0 * u)


def ease_out_cubic(u: float) -> float:
    u = clamp01(u)
    return 1.0 - (1.0 - u) ** 3


def sample_pos(arr: np.ndarray, t_float: float) -> float:
    if t_float <= 0:
        return float(arr[0])
    if t_float >= len(arr) - 1:
        return float(arr[-1])
    i = int(math.floor(t_float))
    frac = t_float - i
    return float(arr[i]) * (1.0 - frac) + float(arr[i + 1]) * frac


# ---------------------------------------------------------------------------
# 3. Timeline Mapping (30 fps, 36 seconds = 1080 frames)
# ---------------------------------------------------------------------------

FPS = 30
WIDTH, HEIGHT = 1920, 1080
DPI = 100

S_INTRO_END = 4.5        # Act 1: Title, [-25, 25] Binomial(50,1/2), 3 searchers at 0
S_ENV_END = 13.0         # Act 2: Grand Theorem A (N-to-2 Clamped Envelope Visual)
S_SIM_START = 13.0       # Act 3: Optimal 3-person simulation on [-25, 25]
S_PRE_FIND_END = 22.0    # Rounds before discovery round
S_FIND_ARRIVE = 25.0     # Discovery round outward leg -> hit TARGET_X
S_FIND_HOLD = 26.8       # Dramatic pause on discovery
S_FINISH_ARRIVE = 30.0   # Return leg -> all 3 meet at cell 0
TOTAL_SEC = 36.0         # Act 4: Summary & N >= 2 collapse takeaway
TOTAL_FRAMES = int(TOTAL_SEC * FPS)


def sec_to_sim_time(sec: float) -> float:
    if sec <= S_SIM_START:
        return 0.0
    if sec <= S_PRE_FIND_END:
        u = (sec - S_SIM_START) / (S_PRE_FIND_END - S_SIM_START)
        return float(T_FIND_ROUND_START) * u
    if sec <= S_FIND_ARRIVE:
        u = (sec - S_PRE_FIND_END) / (S_FIND_ARRIVE - S_PRE_FIND_END)
        return float(T_FIND_ROUND_START) + float(T_FIND - T_FIND_ROUND_START) * smoothstep(u)
    if sec <= S_FIND_HOLD:
        return float(T_FIND)
    if sec <= S_FINISH_ARRIVE:
        u = (sec - S_FIND_HOLD) / (S_FINISH_ARRIVE - S_FIND_HOLD)
        return float(T_FIND) + float(T_FINISH - T_FIND) * smoothstep(u)
    return float(T_FINISH)


# ---------------------------------------------------------------------------
# 4. Frame Renderer
# ---------------------------------------------------------------------------

xs_grid = np.arange(-N_GRID, N_GRID + 1)
ys_prob = np.array([probs_float[k] for k in xs_grid])
max_prob = float(np.max(ys_prob))


def render_frame(frame_idx: int, fig: plt.Figure):
    sec = frame_idx / FPS
    fig.clear()
    fig.patch.set_facecolor(BG)

    # Full-canvas HUD overlay
    ax_hud = fig.add_axes([0, 0, 1, 1])
    ax_hud.set_facecolor("none")
    ax_hud.set_xlim(0, 1)
    ax_hud.set_ylim(0, 1)
    ax_hud.axis("off")

    # Top header
    title_alpha = ease_out_cubic(sec / 1.2)
    ax_hud.text(
        0.04, 0.945,
        r"3-Person Optimal Particle Search on $[-25,\, 25]$",
        fontsize=28, fontweight="bold", color=TEXT_WHITE, alpha=title_alpha,
        va="center", ha="left",
    )
    ax_hud.text(
        0.04, 0.903,
        r"$X \sim \mathrm{Binomial}(50,\,\frac{1}{2}) - 25$  |  No remote communication  |  All 3 must return to $0$",
        fontsize=14.5, color=TEXT_MUTED, alpha=title_alpha,
        va="center", ha="left",
    )

    # Phase badge top-right
    if sec < S_INTRO_END:
        phase_txt, phase_col = "ACT 1 · 3-SEARCHER SETUP", PURPLE_3B1B
    elif sec < S_ENV_END:
        phase_txt, phase_col = "ACT 2 · N-TO-2 ENVELOPE THEOREM", GOLD_3B1B
    elif sec < S_FINISH_ARRIVE:
        phase_txt, phase_col = "ACT 3 · OPTIMAL 3-PERSON SEARCH", BLUE_3B1B
    else:
        phase_txt, phase_col = "COMPLETE · 2 SEARCHERS SUFFICE", GREEN_3B1B

    badge = FancyBboxPatch(
        (0.70, 0.90), 0.26, 0.062,
        boxstyle="round,pad=0.008,rounding_size=0.012",
        facecolor="#121824", edgecolor=phase_col, linewidth=1.8, alpha=title_alpha,
    )
    ax_hud.add_patch(badge)
    ax_hud.text(
        0.83, 0.931, phase_txt, fontsize=13.5, fontweight="bold",
        color=phase_col, ha="center", va="center", alpha=title_alpha,
    )

    # -----------------------------------------------------------------------
    # Main Top Panel: Binomial Distribution + 1D Axis [-25, 25]
    # -----------------------------------------------------------------------
    ax_line = fig.add_axes([0.045, 0.49, 0.91, 0.365])
    ax_line.set_facecolor(BG)
    ax_line.set_xlim(-26.8, 26.8)
    ax_line.set_ylim(-0.36, 1.24)
    ax_line.axis("off")

    t_sim = sec_to_sim_time(sec)
    t_idx = min(int(math.floor(t_sim)), len(EXP_L) - 1)
    cur_exp_l = int(EXP_L[t_idx]) if sec >= S_SIM_START else 0
    cur_exp_r = int(EXP_R[t_idx]) if sec >= S_SIM_START else 0

    bar_grow = ease_out_cubic((sec - 0.5) / 1.8)
    for k, p_val in zip(xs_grid, ys_prob):
        h = (p_val / max_prob) * 0.92 * bar_grow
        if sec >= S_SIM_START and cur_exp_l <= k <= cur_exp_r:
            col = GREEN_3B1B if k == TARGET_X and t_sim >= T_FIND else "#2C4257"
            alp = 0.95 if k == TARGET_X and t_sim >= T_FIND else 0.55
        else:
            col = PURPLE_3B1B
            alp = 0.85
        ax_line.bar(k, h, width=0.72, bottom=0.05, color=col, alpha=alp,
                    edgecolor="#111622", linewidth=0.5, zorder=2)

    # Number line & ticks
    ax_line.plot([-25.6, 25.6], [0.0, 0.0], color="#4C566A", lw=2.2, zorder=3)
    for k in range(-25, 26):
        major = (k % 5 == 0)
        tk_h = 0.042 if major else 0.018
        ax_line.plot([k, k], [-tk_h, tk_h], color=TEXT_WHITE if major else "#3B4252",
                     lw=1.4 if major else 0.8, zorder=3)
        if major:
            lbl = f"{k:+d}" if k != 0 else "0"
            ax_line.text(k, -0.115, lbl, color=TEXT_WHITE if k == 0 else TEXT_MUTED,
                         fontsize=12.5 if k == 0 else 11, ha="center", va="top",
                         fontweight="bold" if k == 0 else "normal")

    # Show optimal check-in depth brackets once in Act 3
    if sec >= S_SIM_START:
        bracket_alpha = smoothstep((sec - S_SIM_START) / 0.8) * 0.55
        for p in opt_peaks:
            ax_line.plot([-p, -p], [0.0, -0.055], color=BLUE_3B1B, lw=1.4, alpha=bracket_alpha)
            ax_line.plot([p, p], [0.0, -0.055], color=RED_3B1B, lw=1.4, alpha=bracket_alpha)

    # Explored interval highlight bar on the axis
    if sec >= S_SIM_START and (cur_exp_l < 0 or cur_exp_r > 0):
        ax_line.plot([cur_exp_l, cur_exp_r], [0.0, 0.0], color=GREEN_3B1B, lw=4.5, alpha=0.55, zorder=4)

    # Target particle marker (hidden pulse before discovery, golden burst at discovery)
    if sec >= S_SIM_START:
        found_now = (t_sim >= T_FIND)
        if found_now:
            pulse = 1.0 + 0.25 * math.sin(2 * math.pi * (sec - S_FIND_ARRIVE) * 3.0)
            ax_line.scatter([TARGET_X], [0.0], s=420 * pulse, color=GOLD_3B1B,
                            alpha=0.28, zorder=6)
            ax_line.scatter([TARGET_X], [0.0], s=140, color=YELLOW_BRIGHT,
                            edgecolor=GOLD_3B1B, linewidth=2.0, marker="*", zorder=8)
            ax_line.text(TARGET_X, 1.08, f"PARTICLE FOUND at $x = {TARGET_X}$ ($t = {T_FIND}$)",
                         color=GOLD_3B1B, fontsize=13.5, fontweight="bold",
                         ha="center", va="center",
                         bbox=dict(boxstyle="round,pad=0.3", facecolor="#1E1A08",
                                   edgecolor=GOLD_3B1B, lw=1.4))
            ax_line.plot([TARGET_X, TARGET_X], [0.08, 0.98], color=GOLD_3B1B,
                         ls="--", lw=1.3, alpha=0.75, zorder=5)
        else:
            ax_line.scatter([TARGET_X], [0.0], s=85, color=GOLD_3B1B,
                            alpha=0.35, marker="*", zorder=5)
            ax_line.text(TARGET_X, -0.24, f"hidden target $x={TARGET_X}$",
                         color=GOLD_3B1B, fontsize=10.5, alpha=0.65, ha="center")

    # Draw the 3 searchers on the 1D number line
    p1 = sample_pos(X1, t_sim) if sec >= S_SIM_START else 0.0
    p2 = sample_pos(X2, t_sim) if sec >= S_SIM_START else 0.0
    p3 = sample_pos(X3, t_sim) if sec >= S_SIM_START else 0.0

    # Vertical separation slightly at t=0 so all 3 dots are clearly distinct
    sep = 0.0 if (sec >= S_SIM_START and abs(p1 - p2) > 0.4) else 0.06
    ax_line.scatter([p1], [sep], s=230, color=BLUE_3B1B, edgecolor=TEXT_WHITE, lw=1.6, zorder=9)
    ax_line.scatter([p2], [-sep], s=230, color=RED_3B1B, edgecolor=TEXT_WHITE, lw=1.6, zorder=9)
    ax_line.scatter([p3], [0.0], s=210, color=TEAL_3B1B, edgecolor=TEXT_WHITE, lw=1.6,
                    marker="D", zorder=10)

    # Compact floating labels for agents
    if sec < S_SIM_START:
        ax_line.text(-5.2, 0.20, "Agent 1", color=BLUE_3B1B, fontsize=12.5, fontweight="bold", ha="center")
        ax_line.text(5.2, 0.20, "Agent 2", color=RED_3B1B, fontsize=12.5, fontweight="bold", ha="center")
        ax_line.text(0.0, -0.27, "Agent 3 (starts at 0)", color=TEAL_3B1B, fontsize=12, fontweight="bold", ha="center")
    else:
        ax_line.text(p1, 0.16, "1", color=BLUE_3B1B, fontsize=11.5, fontweight="bold", ha="center")
        ax_line.text(p2, 0.16, "2", color=RED_3B1B, fontsize=11.5, fontweight="bold", ha="center")
        ax_line.text(0.0, -0.265, "Agent 3: Anchor at 0", color=TEAL_3B1B,
                     fontsize=11.5, fontweight="bold", ha="center")

    # -----------------------------------------------------------------------
    # Bottom-Left Panel: Spacetime Diagram (Act 2: Envelope Theorem; Act 3-4: Live Simulation)
    # -----------------------------------------------------------------------
    ax_st = fig.add_axes([0.055, 0.075, 0.545, 0.365])
    ax_st.set_facecolor(PANEL_BG)
    for spine in ax_st.spines.values():
        spine.set_color("#2A3448")
        spine.set_linewidth(1.2)

    if sec < S_ENV_END:
        # ACT 1 & ACT 2: Visualize the N-to-2 Envelope Reduction on a 3-agent crisscrossing example
        ax_st.set_xlim(0, 20.5)
        ax_st.set_ylim(-6.8, 7.2)
        ax_st.axhline(0, color="#3B4252", lw=1.0, ls="--")
        ax_st.set_xlabel("Time $t$", fontsize=12, color=TEXT_MUTED)
        ax_st.set_ylabel("Position $x$", fontsize=12, color=TEXT_MUTED)
        ax_st.tick_params(colors=TEXT_MUTED, labelsize=10)
        ax_st.grid(color=GRID_COL, alpha=0.5, lw=0.7)

        if sec < S_INTRO_END:
            u_draw = smoothstep((sec - 1.5) / 2.8)
            k_end = max(2, int(round(u_draw * 20)) + 1)
            ax_st.set_title("Any 3-Searcher Strategy $(y_1, y_2, y_3)$ in Spacetime",
                            fontsize=13.5, color=TEXT_WHITE, pad=8)
            ax_st.plot(DEMO_T[:k_end], DEMO_Y1[:k_end], color=BLUE_3B1B, lw=2.2, label="$y_1(t)$")
            ax_st.plot(DEMO_T[:k_end], DEMO_Y2[:k_end], color=RED_3B1B, lw=2.2, label="$y_2(t)$")
            ax_st.plot(DEMO_T[:k_end], DEMO_Y3[:k_end], color=TEAL_3B1B, lw=2.2, label="$y_3(t)$")
            ax_st.legend(loc="upper right", facecolor="#111622", edgecolor="#2A3448",
                         fontsize=10.5, labelcolor=TEXT_WHITE, ncol=3)
        else:
            # Act 2: fade raw 3 agents slightly and draw the clamped 2-agent envelope (L, R) + Agent 3 = 0
            u_env = smoothstep((sec - S_INTRO_END) / 3.0)
            u_cone = smoothstep((sec - (S_INTRO_END + 3.5)) / 2.5)
            ax_st.set_title(r"Clamped Envelope $L(t)=\min(0,y_i),\; R(t)=\max(0,y_i)$ Dominates Pointwise",
                            fontsize=13, color=GOLD_3B1B, pad=8)
            raw_alp = 0.85 - 0.55 * u_env
            ax_st.plot(DEMO_T, DEMO_Y1, color=BLUE_3B1B, lw=1.4, alpha=raw_alp, ls=":")
            ax_st.plot(DEMO_T, DEMO_Y2, color=RED_3B1B, lw=1.4, alpha=raw_alp, ls=":")
            ax_st.plot(DEMO_T, DEMO_Y3, color=TEAL_3B1B, lw=1.4, alpha=raw_alp, ls=":")

            # Draw envelope trajectories progressively
            k_env = max(2, int(round(u_env * 20)) + 1)
            ax_st.plot(DEMO_T[:k_env], DEMO_L[:k_env], color=BLUE_3B1B, lw=3.2,
                       label=r"Left $L(t) \leq 0$")
            ax_st.plot(DEMO_T[:k_env], DEMO_R[:k_env], color=RED_3B1B, lw=3.2,
                       label=r"Right $R(t) \geq 0$")
            ax_st.plot(DEMO_T[:k_env], np.zeros(k_env), color=TEAL_3B1B, lw=2.6, ls="--",
                       label=r"Agent 3: $0$")

            # Light-cone midpoint highlight for x = +6 (discovered at t_0 = 10, T* = 20, t_m = 18? Let's show x=+5 at t0=5)
            if u_cone > 0.01:
                t0_d, x_d, t_star_d = 5, 5, 10
                tm_d = (t_star_d + t0_d + abs(x_d)) // 2  # = 10
                poly = Polygon(
                    [(t0_d, x_d), (t_star_d, x_d - (t_star_d - t0_d)), (t_star_d, x_d + (t_star_d - t0_d))],
                    closed=True, facecolor=GOLD_3B1B, alpha=0.14 * u_cone, edgecolor=GOLD_3B1B, lw=1.0,
                )
                ax_st.add_patch(poly)
                ax_st.scatter([t0_d], [x_d], s=90, color=GOLD_3B1B, zorder=8, alpha=u_cone)
                ax_st.scatter([tm_d], [0], s=85, color=GREEN_3B1B, zorder=8, alpha=u_cone)
                ax_st.text(t0_d + 0.4, x_d + 0.45, r"$(t_0, x)$", color=GOLD_3B1B,
                           fontsize=10.5, alpha=u_cone, fontweight="bold")
                ax_st.text(tm_d + 0.4, -1.0, r"midpoint $t_m$", color=GREEN_3B1B,
                           fontsize=10.5, alpha=u_cone, fontweight="bold")

            ax_st.legend(loc="upper right", facecolor="#111622", edgecolor="#2A3448",
                         fontsize=10, labelcolor=TEXT_WHITE, ncol=3)
    else:
        # ACT 3 & ACT 4: Live Spacetime Worldlines of Optimal 3-Person Search
        t_max_plot = max(T_FINISH + 6, 40)
        ax_st.set_xlim(0, t_max_plot)
        ax_st.set_ylim(-26.5, 26.5)
        ax_st.axhline(0, color="#3B4252", lw=1.0, ls="--")
        ax_st.axhline(TARGET_X, color=GOLD_3B1B, lw=1.0, ls=":", alpha=0.45)
        ax_st.set_xlabel("Time $t$ (steps)", fontsize=12, color=TEXT_MUTED)
        ax_st.set_ylabel("Position $x$", fontsize=12, color=TEXT_MUTED)
        ax_st.tick_params(colors=TEXT_MUTED, labelsize=10)
        ax_st.grid(color=GRID_COL, alpha=0.45, lw=0.7)
        ax_st.set_title("Live Spacetime Worldlines: Optimal 3-Person Schedule",
                        fontsize=13, color=TEXT_WHITE, pad=8)

        n_pts = min(int(math.floor(t_sim)) + 1, len(X1))
        t_seg = np.arange(n_pts, dtype=float)
        x1_seg = X1[:n_pts]
        x2_seg = X2[:n_pts]
        x3_seg = X3[:n_pts]

        if n_pts < len(X1) and t_sim > n_pts - 1:
            t_seg = np.append(t_seg, t_sim)
            x1_seg = np.append(x1_seg, p1)
            x2_seg = np.append(x2_seg, p2)
            x3_seg = np.append(x3_seg, p3)

        ax_st.plot(t_seg, x1_seg, color=BLUE_3B1B, lw=2.6, label="Agent 1 ($L$)")
        ax_st.plot(t_seg, x2_seg, color=RED_3B1B, lw=2.6, label="Agent 2 ($R$)")
        ax_st.plot(t_seg, x3_seg, color=TEAL_3B1B, lw=2.4, ls="--", label="Agent 3 ($0$)")

        ax_st.scatter([t_sim], [p1], s=70, color=BLUE_3B1B, edgecolor=TEXT_WHITE, lw=1.1, zorder=8)
        ax_st.scatter([t_sim], [p2], s=70, color=RED_3B1B, edgecolor=TEXT_WHITE, lw=1.1, zorder=8)
        ax_st.scatter([t_sim], [p3], s=65, color=TEAL_3B1B, edgecolor=TEXT_WHITE, lw=1.1, marker="D", zorder=9)

        if t_sim >= T_FIND:
            ax_st.scatter([T_FIND], [TARGET_X], s=130, color=YELLOW_BRIGHT,
                          edgecolor=GOLD_3B1B, lw=1.5, marker="*", zorder=10)
            ax_st.annotate(
                f"Found\n($t={T_FIND}$)", xy=(T_FIND, TARGET_X),
                xytext=(T_FIND + 3.5, TARGET_X - 7.5),
                color=GOLD_3B1B, fontsize=10, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=GOLD_3B1B, lw=1.3),
            )
        if t_sim >= T_FINISH - 0.05:
            ax_st.scatter([T_FINISH], [0], s=130, color=GREEN_3B1B,
                          edgecolor=TEXT_WHITE, lw=1.5, zorder=10)
            ax_st.annotate(
                f"All 3 at 0\n($t={T_FINISH}$)", xy=(T_FINISH, 0),
                xytext=(max(T_FINISH - 17, 2), 11),
                color=GREEN_3B1B, fontsize=10, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=GREEN_3B1B, lw=1.3),
            )

        ax_st.legend(loc="upper left", facecolor="#111622", edgecolor="#2A3448",
                     fontsize=9.8, labelcolor=TEXT_WHITE, ncol=3)

    # -----------------------------------------------------------------------
    # Bottom-Right Panel: Mathematical Theorems & Live Telemetry Card
    # -----------------------------------------------------------------------
    ax_info = fig.add_axes([0.625, 0.075, 0.33, 0.365])
    ax_info.set_facecolor("none")
    ax_info.set_xlim(0, 1)
    ax_info.set_ylim(0, 1)
    ax_info.axis("off")

    card = FancyBboxPatch(
        (0.0, 0.0), 1.0, 1.0,
        boxstyle="round,pad=0.02,rounding_size=0.035",
        facecolor=PANEL_BG, edgecolor="#2A3448", linewidth=1.6,
    )
    ax_info.add_patch(card)

    if sec < S_INTRO_END:
        ax_info.text(0.06, 0.87, "THE 3-SEARCHER QUESTION", fontsize=13.5,
                     fontweight="bold", color=PURPLE_3B1B)
        ax_info.text(0.06, 0.72, "All 3 agents start at cell $0$:", fontsize=12.5, color=TEXT_WHITE)
        ax_info.text(0.08, 0.58, "• No remote communication", fontsize=11.8, color=TEXT_MUTED)
        ax_info.text(0.08, 0.46, "• No marks or hints left in cells", fontsize=11.8, color=TEXT_MUTED)
        ax_info.text(0.08, 0.34, "• Ends when particle found & all 3 at $0$", fontsize=11.8, color=TEXT_MUTED)
        ax_info.text(0.06, 0.14,
                     "Can a 3rd searcher beat 2 searchers?",
                     fontsize=13, fontweight="bold", color=GOLD_3B1B)

    elif sec < S_ENV_END:
        ax_info.text(0.06, 0.88, "GRAND THEOREM A (N → 2)", fontsize=13.5,
                     fontweight="bold", color=GOLD_3B1B)
        ax_info.text(0.06, 0.72,
                     r"$L(t) = \min(0,\, y_1, y_2, y_3) \leq 0$",
                     fontsize=13.5, color=BLUE_3B1B)
        ax_info.text(0.06, 0.58,
                     r"$R(t) = \max(0,\, y_1, y_2, y_3) \geq 0$",
                     fontsize=13.5, color=RED_3B1B)
        ax_info.text(0.06, 0.43,
                     r"At $t_m = \frac{T^* + t_0 + |x|}{2} \in \mathbb{N}$:",
                     fontsize=12.5, color=GREEN_3B1B)
        ax_info.text(0.06, 0.27,
                     r"$T(x \mid L, R, 0) \;\leq\; T(x \mid y_1, y_2, y_3)$",
                     fontsize=13.5, fontweight="bold", color=TEXT_WHITE)
        ax_info.text(0.06, 0.11,
                     r"$\Rightarrow$ Agent 3 stays at $0$ (zero loss!)",
                     fontsize=12.5, fontweight="bold", color=TEAL_3B1B)

    else:
        cur_round = int(ROUND_IDX[t_idx])
        ax_info.text(0.06, 0.88, "OPTIMAL 3-PERSON TELEMETRY", fontsize=13,
                     fontweight="bold", color=BLUE_3B1B)

        peaks_str = ", ".join(str(p) for p in opt_peaks)
        ax_info.text(0.06, 0.75, f"Optimal depths:  [{peaks_str}]",
                     fontsize=11.5, color=TEXT_WHITE)
        ax_info.text(0.06, 0.63,
                     f"Time $t = {t_sim:5.1f}$   |   Round {cur_round} / {len(opt_peaks)}",
                     fontsize=12.5, fontweight="bold", color=GOLD_3B1B)
        ax_info.text(0.06, 0.50,
                     f"Agent 1: $x_1 = {p1:+5.1f}$", fontsize=11.8, color=BLUE_3B1B)
        ax_info.text(0.53, 0.50,
                     f"Agent 2: $x_2 = {p2:+5.1f}$", fontsize=11.8, color=RED_3B1B)
        ax_info.text(0.06, 0.38,
                     f"Agent 3: $x_3 =   0.0$  (optimal anchor)", fontsize=11.8, color=TEAL_3B1B)

        # Bottom summary metrics
        ax_info.plot([0.06, 0.94], [0.29, 0.29], color="#2A3448", lw=1.0)
        ax_info.text(0.06, 0.18,
                     rf"$\mathbb{{E}}[T^*_{{N=3}}] = \mathbb{{E}}[T^*_{{N=2}}] = {opt_exp:.3f}$",
                     fontsize=13, fontweight="bold", color=GREEN_3B1B)
        ax_info.text(0.06, 0.06,
                     rf"Wireless LB $2\mathbb{{E}}[|X|] = {wireless_lb:.3f}$  |  $N \geq 2$ invariant",
                     fontsize=10.8, color=TEXT_MUTED)


# ---------------------------------------------------------------------------
# 5. Render to MP4 via FFmpeg
# ---------------------------------------------------------------------------

def main():
    out_dir = "/working_dir/c_756ad86ed9266210/artifacts/file_generation/ttl=63d/output"
    os.makedirs(out_dir, exist_ok=True)
    out_mp4 = os.path.join(out_dir, "finding_particle_3people_3b1b.mp4")

    cmd = [
        "ffmpeg", "-y",
        "-f", "rawvideo",
        "-vcodec", "rawvideo",
        "-s", f"{WIDTH}x{HEIGHT}",
        "-pix_fmt", "rgba",
        "-r", str(FPS),
        "-i", "-",
        "-c:v", "libx264",
        "-pix_fmt", "yuv420p",
        "-crf", "18",
        "-preset", "fast",
        "-movflags", "+faststart",
        out_mp4,
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stderr=subprocess.PIPE)
    fig = plt.figure(figsize=(WIDTH / DPI, HEIGHT / DPI), dpi=DPI)

    # Save 3 preview keyframes to inspect visual polish
    preview_dir = "/working_dir/c_756ad86ed9266210/artifacts/file_generation/ttl=63d/intermediate"
    os.makedirs(preview_dir, exist_ok=True)
    preview_frames = {
        int(2.5 * FPS): "preview_act1.png",
        int(10.5 * FPS): "preview_act2.png",
        int(26.0 * FPS): "preview_act3_found.png",
        int(34.0 * FPS): "preview_act4_end.png",
    }

    for f in range(TOTAL_FRAMES):
        render_frame(f, fig)
        fig.canvas.draw()
        buf = np.asarray(fig.canvas.buffer_rgba())
        proc.stdin.write(buf.tobytes())
        if f in preview_frames:
            fig.savefig(os.path.join(preview_dir, preview_frames[f]), dpi=DPI, facecolor=BG)
        if (f + 1) % 180 == 0:
            print(f"Rendered {f + 1}/{TOTAL_FRAMES} frames...")

    proc.stdin.close()
    err = proc.stderr.read().decode("utf-8", errors="ignore")
    ret = proc.wait()
    if ret != 0:
        raise RuntimeError(f"FFmpeg failed (code {ret}):\n{err}")
    print(f"Video saved successfully to {out_mp4} ({os.path.getsize(out_mp4) / 1e6:.2f} MB)")


if __name__ == "__main__":
    main()
