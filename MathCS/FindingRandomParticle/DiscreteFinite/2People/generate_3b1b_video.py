#!/usr/bin/env python3
"""
3Blue1Brown-Style Mathematical Animation:
Finding a Random Particle on [-25, 25] with Two Searchers (Target at x = +16)

Computes the exact optimal 2-person face-to-face find-and-return-to-0 strategy
for the shifted Binomial(50, 1/2) distribution on [-25, 25] via backward dynamic
programming, then renders a 1920x1080 30fps 3Blue1Brown-aesthetic MP4 video
using Matplotlib (Computer Modern math typography) piped directly to FFmpeg.
"""

import math
import subprocess
from fractions import Fraction
from math import comb
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle, Rectangle

# ---------------------------------------------------------------------------
# 1. Exact Dynamic Programming Solver on [-25, 25]
# ---------------------------------------------------------------------------

N = 25
TARGET_X = 16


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


probs_frac = {k: Fraction(comb(2 * N, k + N), 2 ** (2 * N)) for k in range(-N, N + 1)}
probs_float = {k: float(v) for k, v in probs_frac.items()}
opt_exp_frac, opt_peaks = solve_symmetric_dp(N, probs_frac)
opt_exp = float(opt_exp_frac)
e_abs = sum(float(p) * abs(k) for k, p in probs_frac.items())
wireless_lb = 2.0 * e_abs
naive_exp = 50.0 * (1.0 - probs_float[0])

# Build step-by-step trajectories up to completion when target is at +16
def build_episode(peaks: list[int], target: int):
    """Build exact discrete-time positions (x1[t], x2[t]), explored bounds, and events."""
    x1 = [0]
    x2 = [0]
    exp_l = [0]
    exp_r = [0]
    round_idx = [0]
    sync_times = []
    t_find = None
    t_finish = None

    cur_l, cur_r = 0, 0
    for r_i, p in enumerate(peaks, start=1):
        # Outward leg: 0 -> -p and 0 -> +p
        for step in range(1, p + 1):
            nx1, nx2 = -step, step
            x1.append(nx1)
            x2.append(nx2)
            cur_l = min(cur_l, nx1)
            cur_r = max(cur_r, nx2)
            exp_l.append(cur_l)
            exp_r.append(cur_r)
            round_idx.append(r_i)
            if t_find is None and (nx1 == target or nx2 == target):
                t_find = len(x1) - 1
        # Return leg: -p -> 0 and +p -> 0
        for step in range(p - 1, -1, -1):
            nx1, nx2 = -step, step
            x1.append(nx1)
            x2.append(nx2)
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
        np.array(exp_l, dtype=int),
        np.array(exp_r, dtype=int),
        np.array(round_idx, dtype=int),
        sync_times,
        t_find,
        t_finish,
    )


X1, X2, EXP_L, EXP_R, ROUND_IDX, SYNC_TIMES, T_FIND, T_FINISH = build_episode(opt_peaks, TARGET_X)
print(f"Optimal peaks: {opt_peaks}")
print(f"E[T*] = {opt_exp:.4f}, Wireless LB = {wireless_lb:.4f}, Naive = {naive_exp:.4f}")
print(f"Target +{TARGET_X}: found at t={T_FIND}, both returned at t={T_FINISH}")

# ---------------------------------------------------------------------------
# 2. 3Blue1Brown Palette & Easing Utilities
# ---------------------------------------------------------------------------

BG = "#000000"
PANEL_BG = "#0B0F17"
GRID_COL = "#1B2332"
TEXT_WHITE = "#ECEFF4"
TEXT_MUTED = "#8B949E"
BLUE_3B1B = "#58C4DD"      # Agent 1 (Left)
RED_3B1B = "#FC6255"       # Agent 2 (Right)
GOLD_3B1B = "#F4D03F"      # Particle / Discovery
YELLOW_BRIGHT = "#FFFF55"
GREEN_3B1B = "#83C167"     # Explored / Complete
PURPLE_3B1B = "#9A72AC"    # Distribution bars
TEAL_3B1B = "#5CD0B3"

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


def lerp(a: float, b: float, u: float) -> float:
    return a + (b - a) * u


def sample_pos(arr: np.ndarray, t_float: float) -> float:
    if t_float <= 0:
        return float(arr[0])
    if t_float >= len(arr) - 1:
        return float(arr[-1])
    i = int(math.floor(t_float))
    frac = t_float - i
    return float(arr[i]) * (1.0 - frac) + float(arr[i + 1]) * frac


# ---------------------------------------------------------------------------
# 3. Timeline Mapping (30 fps, 34 seconds = 1020 frames)
# ---------------------------------------------------------------------------

FPS = 30
WIDTH, HEIGHT = 1920, 1080
DPI = 100

# Segment boundaries in seconds:
S_INTRO_END = 4.5          # Title + Grid + Binomial bars appear
S_DP_END = 9.0             # Bellman equation + optimal check-in brackets
S_SIM_START = 9.0
# Simulation runs t = 0 -> 120 with dramatic slow-down around discovery (t=104) & finish (t=120):
#   t in [0, 88]    (Rounds 1-5): 11.5s  (9.0 -> 20.5)
#   t in [88, 104]  (Round 6 out): 3.2s  (20.5 -> 23.7)
#   Discovery pause at t=104:      1.6s  (23.7 -> 25.3)
#   t in [104, 120] (Return to 0): 3.2s  (25.3 -> 28.5)
#   Completion celebration + outro: 5.5s (28.5 -> 34.0)
S_R5_END = 20.5
S_FIND_ARRIVE = 23.7
S_FIND_HOLD = 25.3
S_FINISH_ARRIVE = 28.5
TOTAL_SEC = 34.0
TOTAL_FRAMES = int(TOTAL_SEC * FPS)


def sec_to_sim_time(sec: float) -> float:
    if sec <= S_SIM_START:
        return 0.0
    if sec <= S_R5_END:
        u = (sec - S_SIM_START) / (S_R5_END - S_SIM_START)
        return 88.0 * u
    if sec <= S_FIND_ARRIVE:
        u = (sec - S_R5_END) / (S_FIND_ARRIVE - S_R5_END)
        return 88.0 + 16.0 * smoothstep(u)
    if sec <= S_FIND_HOLD:
        return float(T_FIND)
    if sec <= S_FINISH_ARRIVE:
        u = (sec - S_FIND_HOLD) / (S_FINISH_ARRIVE - S_FIND_HOLD)
        return float(T_FIND) + float(T_FINISH - T_FIND) * smoothstep(u)
    return float(T_FINISH)


# ---------------------------------------------------------------------------
# 4. Frame Renderer
# ---------------------------------------------------------------------------

xs_grid = np.arange(-N, N + 1)
ys_prob = np.array([probs_float[k] for k in xs_grid])
max_prob = float(np.max(ys_prob))


def render_frame(frame_idx: int, fig: plt.Figure):
    sec = frame_idx / FPS
    fig.clear()
    fig.patch.set_facecolor(BG)

    # Full-canvas overlay axes for titles and HUD
    ax_hud = fig.add_axes([0, 0, 1, 1])
    ax_hud.set_facecolor("none")
    ax_hud.set_xlim(0, 1)
    ax_hud.set_ylim(0, 1)
    ax_hud.axis("off")

    # Main top axes: Probability distribution + [-25, 25] 1D number line
    ax_line = fig.add_axes([0.055, 0.48, 0.89, 0.34])
    ax_line.set_facecolor(BG)
    ax_line.set_xlim(-26.8, 26.8)
    ax_line.set_ylim(-0.36, 1.28)
    ax_line.axis("off")

    # Bottom axes: Live Spacetime Worldline Diagram (x vs t)
    ax_st = fig.add_axes([0.055, 0.07, 0.56, 0.35])
    ax_st.set_facecolor(PANEL_BG)

    # Bottom-right info/math panel
    ax_info = fig.add_axes([0.64, 0.07, 0.305, 0.35])
    ax_info.set_facecolor("none")
    ax_info.set_xlim(0, 1)
    ax_info.set_ylim(0, 1)
    ax_info.axis("off")

    # --- Header Title ---
    title_alpha = smoothstep(sec / 1.0)
    ax_hud.text(
        0.5, 0.945,
        r"Finding a Random Particle: 2-Person Optimal Strategy on $[-25, 25]$",
        ha="center", va="center", fontsize=26, color=TEXT_WHITE, alpha=title_alpha,
        weight="bold",
    )
    sub_alpha = smoothstep((sec - 0.5) / 1.0)
    ax_hud.text(
        0.5, 0.895,
        r"Shifted $\mathrm{Binomial}(50, \frac{1}{2})$  $\cdot$  Face-to-Face Communication Only  $\cdot$  Hidden Target at $x = +16$",
        ha="center", va="center", fontsize=15, color=TEXT_MUTED, alpha=sub_alpha,
    )

    # --- Simulation State ---
    t_sim = sec_to_sim_time(sec)
    t_int = min(int(math.floor(t_sim)), len(X1) - 1)
    pos1 = sample_pos(X1, t_sim)
    pos2 = sample_pos(X2, t_sim)
    cur_l = int(EXP_L[t_int])
    cur_r = int(EXP_R[t_int])
    found = sec >= S_FIND_ARRIVE - 0.03
    finished = sec >= S_FINISH_ARRIVE - 0.03

    # --- Top Panel: Binomial Bars + 1D Grid ---
    bar_grow = ease_out_cubic((sec - 1.2) / 1.8)
    grid_alpha = smoothstep((sec - 0.4) / 1.0)

    # Draw probability distribution bars above the number line
    for k, pk in zip(xs_grid, ys_prob):
        h = (pk / max_prob) * 0.92 * bar_grow
        if k == TARGET_X and found:
            col = GOLD_3B1B
            alp = 0.95
        elif cur_l <= k <= cur_r and sec >= S_SIM_START:
            col = GREEN_3B1B
            alp = 0.55
        else:
            col = PURPLE_3B1B
            alp = 0.65
        ax_line.add_patch(
            Rectangle((k - 0.36, 0.14), 0.72, h, facecolor=col, edgecolor="none", alpha=alp * grid_alpha)
        )

    # Subtle baseline for distribution
    ax_line.plot([-25.6, 25.6], [0.14, 0.14], color=GRID_COL, lw=1.2, alpha=grid_alpha)
    ax_line.text(
        -25.8, 1.12,
        r"$P(X = k) = \binom{50}{k+25} / 2^{50}$",
        ha="left", va="center", fontsize=13.5, color=PURPLE_3B1B, alpha=bar_grow,
    )

    # Draw 1D discrete grid cells along y = 0
    for k in xs_grid:
        if k == TARGET_X and found:
            fc = GOLD_3B1B
            ec = YELLOW_BRIGHT
            alp = 0.95
        elif cur_l <= k <= cur_r and sec >= S_SIM_START:
            fc = "#1B3B28"
            ec = GREEN_3B1B
            alp = 0.9
        else:
            fc = "#111622"
            ec = "#2B3548"
            alp = 0.9
        ax_line.add_patch(
            Rectangle((k - 0.42, -0.09), 0.84, 0.18, facecolor=fc, edgecolor=ec, lw=0.9, alpha=alp * grid_alpha)
        )

    # Axis tick labels every 5 cells + target +16
    tick_vals = [-25, -20, -15, -10, -5, 0, 5, 10, 15, 20, 25]
    for tv in tick_vals:
        col = TEXT_WHITE if tv == 0 else TEXT_MUTED
        fw = "bold" if tv == 0 else "normal"
        ax_line.text(tv, -0.19, f"{tv:+d}" if tv != 0 else "0",
                     ha="center", va="center", fontsize=11.5, color=col, weight=fw, alpha=grid_alpha)

    # Optimal check-in depth markers (appear during Act 2: sec >= 5.0)
    dp_alpha = smoothstep((sec - 5.0) / 1.2)
    if dp_alpha > 0.01:
        active_peaks = [3, 6, 9, 12, 14, 16]
        for pk in active_peaks:
            is_cur = (sec >= S_SIM_START) and (ROUND_IDX[t_int] > 0) and (opt_peaks[ROUND_IDX[t_int] - 1] == pk)
            mcol = GOLD_3B1B if is_cur else TEAL_3B1B
            malp = dp_alpha * (0.95 if is_cur else 0.45)
            for sgn in (-1, 1):
                ax_line.plot([sgn * pk, sgn * pk], [-0.12, 0.12], color=mcol, lw=1.6 if is_cur else 1.0,
                             ls="--", alpha=malp, zorder=4)
        ax_line.text(
            25.8, 1.12,
            r"Optimal check-ins: $\pm 3, \pm 6, \pm 9, \pm 12, \pm 14, \pm 16, \dots, \pm 25$",
            ha="right", va="center", fontsize=13, color=TEAL_3B1B, alpha=dp_alpha,
        )

    # Hidden particle marker at x = +16 (visible to viewer from sec >= 2.2)
    target_alpha = smoothstep((sec - 2.2) / 1.0)
    if target_alpha > 0.01:
        pulse = 0.5 + 0.5 * math.sin(sec * 5.0)
        if not found:
            ax_line.scatter([TARGET_X], [0.0], s=140 + 70 * pulse, color=GOLD_3B1B,
                            alpha=0.28 * target_alpha, zorder=6)
            ax_line.scatter([TARGET_X], [0.0], s=65, marker="*", color=GOLD_3B1B,
                            edgecolors=YELLOW_BRIGHT, lw=0.8, alpha=0.95 * target_alpha, zorder=7)
            ax_line.text(TARGET_X, -0.30, r"hidden $x=+16$",
                         ha="center", va="center", fontsize=11.5, color=GOLD_3B1B, alpha=0.9 * target_alpha)
        else:
            # Particle moves with Agent 2 back to 0!
            px = pos2 if not finished else 0.0
            ax_line.scatter([px], [0.0], s=260, color=GOLD_3B1B, alpha=0.35, zorder=9)
            ax_line.scatter([px], [0.0], s=110, marker="*", color=YELLOW_BRIGHT,
                            edgecolors=GOLD_3B1B, lw=1.0, zorder=11)

    # Discovery shockwave ring at (+16, t=104)
    if S_FIND_ARRIVE <= sec <= S_FIND_HOLD + 0.6:
        u_burst = clamp01((sec - S_FIND_ARRIVE) / 1.4)
        rad = 0.6 + 3.8 * ease_out_cubic(u_burst)
        ax_line.add_patch(Circle((TARGET_X, 0.0), rad * 0.14, facecolor="none",
                                 edgecolor=YELLOW_BRIGHT, lw=2.5 * (1 - u_burst), alpha=1 - u_burst, zorder=12))
        ax_line.text(
            TARGET_X, 0.65,
            r"$\mathbf{FOUND!}\; x = +16,\; t = 104$",
            ha="center", va="center", fontsize=15, color=YELLOW_BRIGHT,
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#1F1A06", edgecolor=GOLD_3B1B, lw=1.6),
            zorder=15,
        )

    # Sync pulse at origin 0 when agents check in
    for ts, pk, r_i in SYNC_TIMES:
        if abs(t_sim - ts) < 1.2 and sec >= S_SIM_START and not finished:
            u_p = 1.0 - abs(t_sim - ts) / 1.2
            ax_line.scatter([0], [0], s=320 * u_p + 60, facecolors="none",
                            edgecolors=TEAL_3B1B, lw=2.2, alpha=u_p, zorder=12)

    # Completion celebration ring at origin 0
    if finished:
        u_fin = clamp01((sec - S_FINISH_ARRIVE) / 1.2)
        ax_line.scatter([0], [0], s=500 * ease_out_cubic(u_fin) + 120, facecolors="none",
                        edgecolors=GREEN_3B1B, lw=3.0 * (1.0 - 0.5 * u_fin), alpha=0.9, zorder=13)
        ax_line.text(
            0.0, 0.72,
            r"$\mathbf{BOTH\; RETURNED\; TO\; 0}\;\;(t = 120)$",
            ha="center", va="center", fontsize=16, color=GREEN_3B1B,
            bbox=dict(boxstyle="round,pad=0.4", facecolor="#0C1F13", edgecolor=GREEN_3B1B, lw=1.8),
            zorder=15,
        )

    # Draw Agent 1 (Blue) & Agent 2 (Red) with glowing motion trails on the 1D line
    agent_alpha = smoothstep((sec - 1.0) / 0.8)
    if agent_alpha > 0.01:
        if sec >= S_SIM_START and t_int >= 1:
            t_trail0 = max(0, t_int - 4)
            tr1 = np.append(X1[t_trail0:t_int + 1], pos1)
            tr2 = np.append(X2[t_trail0:t_int + 1], pos2)
            ax_line.plot(tr1, np.zeros_like(tr1) + 0.035, color=BLUE_3B1B, lw=3.0, alpha=0.45, zorder=7)
            ax_line.plot(tr2, np.zeros_like(tr2) - 0.035, color=RED_3B1B, lw=3.0, alpha=0.45, zorder=7)

        # Agent 1 (Blue, slightly above center when overlapping at 0)
        y1_off = 0.035 if abs(pos1 - pos2) < 0.5 else 0.0
        y2_off = -0.035 if abs(pos1 - pos2) < 0.5 else 0.0
        ax_line.scatter([pos1], [y1_off], s=260, color=BLUE_3B1B, alpha=0.28 * agent_alpha, zorder=8)
        ax_line.scatter([pos1], [y1_off], s=95, color=BLUE_3B1B, edgecolors=TEXT_WHITE, lw=1.2,
                        alpha=agent_alpha, zorder=10)
        ax_line.scatter([pos2], [y2_off], s=260, color=RED_3B1B, alpha=0.28 * agent_alpha, zorder=8)
        ax_line.scatter([pos2], [y2_off], s=95, color=RED_3B1B, edgecolors=TEXT_WHITE, lw=1.2,
                        alpha=agent_alpha, zorder=10)

        # Floating agent labels
        ax_line.text(pos1, 0.22, r"$A_1$", ha="center", va="bottom", fontsize=12,
                     color=BLUE_3B1B, weight="bold", alpha=agent_alpha)
        ax_line.text(pos2, 0.22 if abs(pos1 - pos2) > 1.8 else -0.28, r"$A_2$",
                     ha="center", va="bottom" if abs(pos1 - pos2) > 1.8 else "top",
                     fontsize=12, color=RED_3B1B, weight="bold", alpha=agent_alpha)

    # --- Bottom-Left Panel: Live Spacetime Worldline Diagram ---
    st_alpha = smoothstep((sec - 3.0) / 1.2)
    ax_st.set_xlim(-20.5, 20.5)
    ax_st.set_ylim(0, 128)
    ax_st.tick_params(colors=TEXT_MUTED, labelsize=10)
    for spine in ax_st.spines.values():
        spine.set_color(GRID_COL)
        spine.set_alpha(st_alpha)
    ax_st.grid(True, color=GRID_COL, alpha=0.55 * st_alpha, lw=0.7)
    ax_st.set_xlabel(r"Position $x \in [-25, 25]$", color=TEXT_MUTED, fontsize=11.5, alpha=st_alpha)
    ax_st.set_ylabel(r"Time $t$", color=TEXT_MUTED, fontsize=11.5, alpha=st_alpha)
    ax_st.set_title(r"Spacetime Worldlines $(x(t), t)$", color=TEXT_WHITE, fontsize=13.5, pad=8, alpha=st_alpha)

    if st_alpha > 0.01:
        # Vertical reference line at x = 0 and hidden target x = +16
        ax_st.axvline(0, color=TEXT_MUTED, lw=0.9, ls=":", alpha=0.5 * st_alpha)
        ax_st.axvline(TARGET_X, color=GOLD_3B1B, lw=1.2, ls="--", alpha=0.55 * st_alpha)
        ax_st.text(TARGET_X + 0.5, 14, r"$x = +16$", color=GOLD_3B1B, fontsize=10.5, alpha=0.85 * st_alpha)

        # Draw worldlines up to t_sim
        if t_sim > 0:
            ts_hist = np.append(np.arange(0, t_int + 1, dtype=float), t_sim)
            x1_hist = np.append(X1[:t_int + 1], pos1)
            x2_hist = np.append(X2[:t_int + 1], pos2)
            ax_st.plot(x1_hist, ts_hist, color=BLUE_3B1B, lw=2.3, alpha=0.95, label=r"Agent 1 (Left)")
            ax_st.plot(x2_hist, ts_hist, color=RED_3B1B, lw=2.3, alpha=0.95, label=r"Agent 2 (Right)")
            ax_st.scatter([pos1], [t_sim], s=55, color=BLUE_3B1B, edgecolors=TEXT_WHITE, lw=0.9, zorder=8)
            ax_st.scatter([pos2], [t_sim], s=55, color=RED_3B1B, edgecolors=TEXT_WHITE, lw=0.9, zorder=8)

            # Mark sync check-in points at x = 0
            for ts, pk, r_i in SYNC_TIMES:
                if t_sim >= ts:
                    c_dot = GREEN_3B1B if ts == T_FINISH else TEAL_3B1B
                    ax_st.scatter([0], [ts], s=48, color=c_dot, zorder=9)
                    ax_st.text(0.8, ts + 1.5, f"R{r_i}: ±{pk}", color=c_dot, fontsize=9, alpha=0.85)

            # Mark discovery star at (+16, 104)
            if found:
                ax_st.scatter([TARGET_X], [T_FIND], s=120, marker="*", color=YELLOW_BRIGHT,
                              edgecolors=GOLD_3B1B, lw=0.9, zorder=10)
                ax_st.text(TARGET_X - 0.8, T_FIND + 3, r"Found $(t=104)$",
                           ha="right", color=GOLD_3B1B, fontsize=10, weight="bold")

        if t_sim > 0:
            ax_st.legend(loc="upper left", frameon=True, facecolor="#0B0F17", edgecolor=GRID_COL,
                         fontsize=10, labelcolor=TEXT_WHITE)

    # --- Bottom-Right Panel: Bellman DP Formula + Live Telemetry ---
    panel_alpha = smoothstep((sec - 4.0) / 1.2)
    if panel_alpha > 0.01:
        ax_info.add_patch(
            FancyBboxPatch(
                (0.0, 0.0), 1.0, 1.0,
                boxstyle="round,pad=0.03,rounding_size=0.04",
                facecolor=PANEL_BG, edgecolor=GRID_COL, lw=1.4, alpha=panel_alpha,
            )
        )
        # Bellman Equation
        ax_info.text(0.5, 0.89, r"Backward Bellman DP", ha="center", va="center",
                     fontsize=14, color=TEAL_3B1B, weight="bold", alpha=panel_alpha)
        ax_info.text(0.5, 0.76,
                     r"$V(d) = \min_{d < p \leq 25}\left(2p \cdot Q(d) + V(p)\right)$",
                     ha="center", va="center", fontsize=14.5, color=TEXT_WHITE, alpha=panel_alpha)

        # Divider line
        ax_info.plot([0.07, 0.93], [0.64, 0.64], color=GRID_COL, lw=1.0, alpha=panel_alpha)

        # Live Telemetry
        r_num = int(ROUND_IDX[t_int])
        r_depth = opt_peaks[r_num - 1] if r_num > 0 else 0
        status_txt = (
            "COMPLETE (Both at 0)" if finished
            else ("RETURNING TO 0" if found
                  else (f"Round {r_num}: Sweep ±{r_depth}" if sec >= S_SIM_START else "Ready at Origin 0"))
        )
        status_col = GREEN_3B1B if finished else (GOLD_3B1B if found else BLUE_3B1B)

        ax_info.text(0.08, 0.54, f"Time:  t = {t_sim:5.1f}", ha="left", va="center",
                     fontsize=14, color=TEXT_WHITE, weight="bold", alpha=panel_alpha)
        ax_info.text(0.08, 0.43, f"Status:  {status_txt}", ha="left", va="center",
                     fontsize=12.5, color=status_col, weight="bold", alpha=panel_alpha)
        ax_info.text(0.08, 0.32, f"Explored:  [{cur_l}, {cur_r:+d}]" if cur_r > 0 else "Explored:  [0, 0]",
                     ha="left", va="center", fontsize=12.5, color=GREEN_3B1B, alpha=panel_alpha)

        # Benchmark Comparison
        ax_info.plot([0.07, 0.93], [0.23, 0.23], color=GRID_COL, lw=1.0, alpha=panel_alpha)
        ax_info.text(0.08, 0.15, rf"Optimal $\mathbb{{E}}[T^*] = {opt_exp:.2f}$",
                     ha="left", va="center", fontsize=12.5, color=GOLD_3B1B, weight="bold", alpha=panel_alpha)
        ax_info.text(0.08, 0.06, rf"Naive $\pm 25$: ${naive_exp:.2f}$   |   $2\mathbb{{E}}[|X|] = {wireless_lb:.2f}$",
                     ha="left", va="center", fontsize=11.5, color=TEXT_MUTED, alpha=panel_alpha)


# ---------------------------------------------------------------------------
# 5. Render MP4 via FFmpeg Pipe
# ---------------------------------------------------------------------------

def render_video(out_path: str):
    fig = plt.figure(figsize=(WIDTH / DPI, HEIGHT / DPI), dpi=DPI, facecolor=BG)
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
        "-preset", "medium",
        "-movflags", "+faststart",
        out_path,
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stderr=subprocess.DEVNULL)
    try:
        for f in range(TOTAL_FRAMES):
            render_frame(f, fig)
            fig.canvas.draw()
            buf = fig.canvas.buffer_rgba()
            proc.stdin.write(bytes(buf))
            if f in (90, 210, 520, 725, 920):
                fig.savefig(f"preview_frame_{f}.png", dpi=100, facecolor=BG)
            if (f + 1) % 150 == 0 or f + 1 == TOTAL_FRAMES:
                print(f"Rendered {f + 1}/{TOTAL_FRAMES} frames...")
    finally:
        proc.stdin.close()
        ret = proc.wait()
        plt.close(fig)
        if ret != 0:
            raise RuntimeError(f"ffmpeg failed with exit code {ret}")
    print(f"Saved video to {out_path}")


if __name__ == "__main__":
    render_video("artifacts/file_generation/ttl=63d/output/finding_particle_2people_3b1b.mp4")
