#!/usr/bin/env python3
"""
Render a 720p MP4 video of an optimal-vs-optimal playthrough on the practical 28-cell
Real-World Monopoly Endgame with 10x smaller rents ($20-$200 rents vs. $2,000 cash each).
Loads the precomputed 625,632-state solution from monopoly_28cell_10x_solution.npz.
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

SHORT_NAMES = [
    "GO", "Medit.", "Baltic", "Read. RR", "Oriental", "Vermont", "Conn.",
    "Visit", "St.Char.", "States", "Virginia", "Penn RR", "St.James", "Tenn.",
    "NewYork", "Parking", "Kentuck.", "Indiana", "Illinois", "B&O RR", "Atlantic",
    "Ventnor", "Marvin", "Safe", "Pacific", "N.Carol.", "Park Pl.", "Boardw.",
]


def cell_center_28(idx: int) -> Tuple[float, float]:
    i = idx % 28
    if i <= 7:
        return (7.0 - i, 0.0)
    elif i <= 14:
        return (0.0, float(i - 7))
    elif i <= 21:
        return (float(i - 14), 7.0)
    else:
        return (7.0, 7.0 - (i - 21))


def interpolate_ring_pos(start_cell: int, steps: int, frac: float) -> Tuple[float, float]:
    total_progress = frac * steps
    c_floor = int(math.floor(total_progress))
    if c_floor >= steps:
        return cell_center_28((start_cell + steps) % 28)
    rem = total_progress - c_floor
    x0, y0 = cell_center_28((start_cell + c_floor) % 28)
    x1, y1 = cell_center_28((start_cell + c_floor + 1) % 28)
    return (x0 + rem * (x1 - x0), y0 + rem * (y1 - y0))


def pick_practical_game(V0, V1, Q0_1, Q0_2, Q1_1, Q1_2, pol0, pol1) -> List[Dict]:
    """
    Find an exciting full optimal-vs-optimal match from (GO, GO, $2,000 vs $2,000)
    with realistic length (~90-160 turns) that showcases repeated 1-die/2-dice switching
    and ends cleanly in bankruptcy.
    """
    M = 400
    best_trace = None
    best_len = 10**9

    for gseed in range(1, 2500):
        rng = random.Random(gseed)
        p0, p1, m0, t = 0, 0, 200, 0  # $2,000 vs $2,000
        trace: List[Dict] = []
        used_d1, used_d2 = 0, 0
        for turn_num in range(1, 165):
            if t == 0:
                d = int(pol0[p0, p1, m0 - 1])
                v_curr = float(V0[p0, p1, m0 - 1])
                q1 = float(Q0_1[p0, p1, m0 - 1])
                q2 = float(Q0_2[p0, p1, m0 - 1])
            else:
                d = int(pol1[p0, p1, m0 - 1])
                v_curr = float(V1[p0, p1, m0 - 1])
                q1 = float(Q1_1[p0, p1, m0 - 1])
                q2 = float(Q1_2[p0, p1, m0 - 1])

            if d == 1:
                used_d1 += 1
                rolls = (rng.randint(1, 6),)
            else:
                used_d2 += 1
                rolls = (rng.randint(1, 6), rng.randint(1, 6))
            step = sum(rolls)

            prev_p0, prev_p1, prev_m0 = p0, p1, m0
            rent_paid = 0
            winner = None
            if t == 0:
                np0 = (p0 + step) % 28
                landed = np0
                if OWNERS_28[np0] == 1 and RAW_RENTS_28[np0] > 0:
                    rent_paid = RAW_RENTS_28[np0]
                    cp = SCALED_PENS_28[np0]
                    if m0 <= cp:
                        nm0 = 0
                        winner = 1
                    else:
                        nm0 = m0 - cp
                else:
                    nm0 = m0
                np1 = p1
                nt = 1
            else:
                np1 = (p1 + step) % 28
                landed = np1
                m1 = M - m0
                if OWNERS_28[np1] == 0 and RAW_RENTS_28[np1] > 0:
                    rent_paid = RAW_RENTS_28[np1]
                    cp = SCALED_PENS_28[np1]
                    if m1 <= cp:
                        nm0 = M
                        winner = 0
                    else:
                        nm0 = m0 + cp
                else:
                    nm0 = m0
                np0 = p0
                nt = 0

            if winner is not None:
                v_next = 1.0 if winner == 0 else 0.0
            else:
                v_next = float(V0[np0, np1, nm0 - 1] if nt == 0 else V1[np0, np1, nm0 - 1])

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

    assert best_trace is not None, "No game found in target turn range"
    return best_trace


def draw_frame(
    out_path: Path,
    p0_xy: Tuple[float, float],
    p1_xy: Tuple[float, float],
    m0_dollars: int,
    v_history: List[float],
    turn_info: Dict,
    phase: str,
    total_turns_est: int,
) -> None:
    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor="#0f172a")
    gs = fig.add_gridspec(2, 2, width_ratios=[1.32, 1.0], height_ratios=[0.78, 1.22],
                          left=0.025, right=0.975, top=0.91, bottom=0.055, wspace=0.14, hspace=0.28)

    fig.suptitle(
        "Practical 28-Cell Monopoly (10× Smaller Rents: $20–$200) — Optimal vs. Optimal (625,632 States)",
        color="#f8fafc", fontsize=13.8, fontweight="bold", y=0.968,
    )

    ax_b = fig.add_subplot(gs[:, 0])
    ax_b.set_facecolor("#0f172a")
    ax_b.set_xlim(-0.68, 7.68)
    ax_b.set_ylim(-0.68, 7.68)
    ax_b.set_aspect("equal")
    ax_b.axis("off")

    landed_cell = turn_info["landed"] if phase in ("land", "victory") else -1

    for i in range(28):
        cx, cy = cell_center_28(i)
        rent = RAW_RENTS_28[i]
        own = OWNERS_28[i]
        if rent == 0:
            fc, ec = "#334155", "#64748b"
        elif own == 0:
            fc, ec = "#1e3a5f", "#38bdf8"
        else:
            fc, ec = "#5c2b14", "#fb923c"

        lw = 1.4
        if i == landed_cell:
            ec = "#facc15" if turn_info["rent_paid"] == 0 else "#ef4444"
            lw = 3.2

        rect = patches.FancyBboxPatch(
            (cx - 0.44, cy - 0.44), 0.88, 0.88,
            boxstyle="round,pad=0.02,rounding_size=0.08",
            facecolor=fc, edgecolor=ec, linewidth=lw, zorder=2,
        )
        ax_b.add_patch(rect)
        ax_b.text(cx, cy + 0.21, SHORT_NAMES[i], ha="center", va="center",
                  color="#f1f5f9", fontsize=6.6, fontweight="bold", zorder=3)
        if rent > 0:
            tag = f"P{own}: ${rent}"
            tcol = "#7dd3fc" if own == 0 else "#fdba74"
        else:
            tag = "SAFE"
            tcol = "#cbd5e1"
        ax_b.text(cx, cy - 0.17, tag, ha="center", va="center",
                  color=tcol, fontsize=6.2, fontweight="bold", zorder=3)

    center_box = patches.FancyBboxPatch(
        (0.85, 0.95), 5.3, 5.1,
        boxstyle="round,pad=0.08,rounding_size=0.22",
        facecolor="#1e293b", edgecolor="#475569", linewidth=1.6, zorder=1,
    )
    ax_b.add_patch(center_box)

    act = turn_info["active"]
    act_name = "Player 0 (Blue)" if act == 0 else "Player 1 (Orange)"
    act_col = "#38bdf8" if act == 0 else "#fb923c"
    ax_b.text(3.5, 5.55, f"TURN {turn_info['turn_num']}  •  {act_name}",
              ha="center", va="center", color=act_col, fontsize=11.5, fontweight="bold", zorder=3)

    d = turn_info["dice"]
    dice_txt = "OPTIMAL CHOICE: 1 DIE" if d == 1 else "OPTIMAL CHOICE: 2 DICE"
    dice_bg = "#0369a1" if d == 1 else "#c2410c"
    badge = patches.FancyBboxPatch(
        (1.45, 4.42), 4.1, 0.72,
        boxstyle="round,pad=0.04,rounding_size=0.14",
        facecolor=dice_bg, edgecolor="#f8fafc", linewidth=1.2, zorder=3,
    )
    ax_b.add_patch(badge)
    ax_b.text(3.5, 4.78, dice_txt, ha="center", va="center",
              color="#ffffff", fontsize=11.5, fontweight="bold", zorder=4)

    q1, q2 = turn_info["q1"], turn_info["q2"]
    if act == 0:
        q_str = f"P0 Win Prob:   1 Die = {100*q1:.2f}%   |   2 Dice = {100*q2:.2f}%"
    else:
        q_str = f"P1 Win Prob:   1 Die = {100*(1-q1):.2f}%   |   2 Dice = {100*(1-q2):.2f}%"
    ax_b.text(3.5, 3.88, q_str, ha="center", va="center",
              color="#cbd5e1", fontsize=8.6, zorder=3)

    rolls = turn_info["rolls"]
    roll_disp = f"[{rolls[0]}]" if len(rolls) == 1 else f"[{rolls[0]}] + [{rolls[1]}] = {sum(rolls)}"
    roll_str = f"Rolled:  {roll_disp}"
    if phase == "move":
        sub_str = f"Advancing {turn_info['step']} cells..."
        sub_col = "#e2e8f0"
    else:
        cname = REAL_WORLD_28_CELLS_10X[turn_info["landed"]][0]
        if turn_info["winner"] is not None:
            wname = "PLAYER 0 WINS!" if turn_info["winner"] == 0 else "PLAYER 1 WINS!"
            sub_str = f"Landed on {cname} (${turn_info['rent_paid']}) → BANKRUPT!\n{wname}"
            sub_col = "#facc15"
        elif turn_info["rent_paid"] > 0:
            sub_str = f"Landed on {cname}  →  Paid ${turn_info['rent_paid']:,} rent!"
            sub_col = "#f87171"
        else:
            sub_str = f"Landed on {cname}  →  Safe (No rent)"
            sub_col = "#4ade80"

    ax_b.text(3.5, 3.05, roll_str, ha="center", va="center",
              color="#f8fafc", fontsize=12.0, fontweight="bold", zorder=3)
    ax_b.text(3.5, 2.05, sub_str, ha="center", va="center",
              color=sub_col, fontsize=10.2, fontweight="bold", zorder=3)
    ax_b.text(3.5, 1.22, "Rents: $20–$200 (10× Smaller)  |  Total Cash: $4,000  |  m ≤ p = Bankrupt",
              ha="center", va="center", color="#94a3b8", fontsize=7.6, zorder=3)

    px0, py0 = p0_xy
    px1, py1 = p1_xy
    off = 0.16 if math.hypot(px0 - px1, py0 - py1) < 0.25 else 0.0
    c0 = patches.Circle((px0 - off, py0 + off * 0.6), 0.22, facecolor="#0ea5e9",
                        edgecolor="#ffffff", linewidth=2.2, zorder=6)
    c1 = patches.Circle((px1 + off, py1 - off * 0.6), 0.22, facecolor="#f97316",
                        edgecolor="#ffffff", linewidth=2.2, zorder=6)
    ax_b.add_patch(c0)
    ax_b.add_patch(c1)
    ax_b.text(px0 - off, py0 + off * 0.6, "P0", ha="center", va="center",
              color="#ffffff", fontsize=7.8, fontweight="bold", zorder=7)
    ax_b.text(px1 + off, py1 - off * 0.6, "P1", ha="center", va="center",
              color="#ffffff", fontsize=7.8, fontweight="bold", zorder=7)

    # Top-Right: Cash Bars
    ax_m = fig.add_subplot(gs[0, 1])
    ax_m.set_facecolor("#1e293b")
    m1_dollars = 4000 - m0_dollars
    bars = ax_m.barh(["Player 1", "Player 0"], [m1_dollars, m0_dollars],
                     color=["#f97316", "#0ea5e9"], height=0.52, edgecolor="#f8fafc", linewidth=0.9)
    ax_m.set_xlim(0, 4450)
    ax_m.set_title("Live Cash Balances (Conserved Total M = $4,000)", color="#f8fafc", fontsize=11, fontweight="bold", pad=8)
    ax_m.tick_params(colors="#cbd5e1", labelsize=9.5)
    for spine in ax_m.spines.values():
        spine.set_color("#475569")
    ax_m.grid(axis="x", color="#334155", alpha=0.6)
    for bar, val in zip(bars, [m1_dollars, m0_dollars]):
        ax_m.text(val + 70, bar.get_y() + bar.get_height()/2, f"${val:,}",
                  va="center", ha="left", color="#f8fafc", fontsize=10.5, fontweight="bold")

    # Bottom-Right: Live Win Probability Curve
    ax_v = fig.add_subplot(gs[1, 1])
    ax_v.set_facecolor("#1e293b")
    xs = list(range(len(v_history)))
    ax_v.plot(xs, [100 * v for v in v_history], color="#38bdf8", linewidth=2.2)
    ax_v.fill_between(xs, [100 * v for v in v_history], 0, color="#38bdf8", alpha=0.14)
    ax_v.axhline(50, color="#94a3b8", linestyle="--", linewidth=1.1, alpha=0.7)
    ax_v.scatter([xs[-1]], [100 * v_history[-1]], color="#facc15", s=60, zorder=5, edgecolor="#0f172a", linewidth=1.2)
    ax_v.set_ylim(-3, 105)
    ax_v.set_xlim(0, max(total_turns_est, len(v_history) + 2))
    ax_v.set_xlabel("Turn Number", color="#cbd5e1", fontsize=9.5)
    ax_v.set_ylabel("Player 0 Optimal Win Prob (%)", color="#cbd5e1", fontsize=9.5)
    ax_v.set_title(f"Exact Optimal Win Probability: P0 = {100*v_history[-1]:.1f}%  |  P1 = {100*(1-v_history[-1]):.1f}%",
                   color="#f8fafc", fontsize=10.8, fontweight="bold", pad=8)
    ax_v.tick_params(colors="#cbd5e1", labelsize=9)
    for spine in ax_v.spines.values():
        spine.set_color("#475569")
    ax_v.grid(color="#334155", alpha=0.6)

    fig.savefig(out_path, dpi=100, facecolor="#0f172a")
    plt.close(fig)


def main() -> None:
    cache = np.load("artifacts/file_generation/ttl=63d/intermediate/monopoly_28cell_10x_solution.npz")
    V0, V1 = cache["V0"], cache["V1"]
    Q0_1, Q0_2, Q1_1, Q1_2 = cache["Q0_1"], cache["Q0_2"], cache["Q1_1"], cache["Q1_2"]
    pol0, pol1 = cache["pol0"], cache["pol1"]

    trace = pick_practical_game(V0, V1, Q0_1, Q0_2, Q1_1, Q1_2, pol0, pol1)
    n_turns = len(trace)
    d1_cnt = sum(1 for tr in trace if tr["dice"] == 1)
    d2_cnt = sum(1 for tr in trace if tr["dice"] == 2)
    print(f"Selected full practical optimal game: {n_turns} turns (1-die: {d1_cnt}, 2-dice: {d2_cnt}), winner = Player {trace[-1]['winner']}")

    frames_dir = Path("artifacts/file_generation/ttl=63d/intermediate/video_frames_10x")
    if frames_dir.exists():
        shutil.rmtree(frames_dir)
    frames_dir.mkdir(parents=True, exist_ok=True)

    frame_idx = 0
    v_hist = [trace[0]["v_before"]]

    # Crisp pacing for ~90-130 turns -> ~35-42s at 24fps (4 move frames + 4 land frames = 8 frames/turn = 0.33s/turn,
    # slower on first 3 turns and final 4 turns so the start & knockout are super readable!)
    for idx_t, tr in enumerate(trace):
        is_highlight = (idx_t < 3) or (idx_t >= n_turns - 4)
        move_frames = 8 if is_highlight else 4
        land_frames = 14 if is_highlight else 4
        if tr["winner"] is not None:
            land_frames = 60

        for f in range(1, move_frames + 1):
            frac = f / move_frames
            if tr["active"] == 0:
                cur_p0 = interpolate_ring_pos(tr["prev_p0"], tr["step"], frac)
                cur_p1 = cell_center_28(tr["prev_p1"])
            else:
                cur_p0 = cell_center_28(tr["prev_p0"])
                cur_p1 = interpolate_ring_pos(tr["prev_p1"], tr["step"], frac)
            draw_frame(frames_dir / f"frame_{frame_idx:05d}.png", cur_p0, cur_p1,
                       tr["prev_m0"], v_hist, tr, "move", n_turns + 2)
            frame_idx += 1

        v_hist = v_hist + [tr["v_after"]]
        end_p0 = cell_center_28(tr["next_p0"])
        end_p1 = cell_center_28(tr["next_p1"])
        ph = "victory" if tr["winner"] is not None else "land"
        for _ in range(land_frames):
            draw_frame(frames_dir / f"frame_{frame_idx:05d}.png", end_p0, end_p1,
                       tr["next_m0"], v_hist, tr, ph, n_turns + 2)
            frame_idx += 1

    out_mp4 = Path("artifacts/file_generation/ttl=63d/output/real_world_28cell_10x_optimal_game.mp4")
    cmd = [
        "ffmpeg", "-y", "-framerate", "24",
        "-i", str(frames_dir / "frame_%05d.png"),
        "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20",
        "-movflags", "+faststart", str(out_mp4),
    ]
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    print(f"Encoded {frame_idx} frames ({frame_idx/24:.1f}s) -> {out_mp4} ({out_mp4.stat().st_size/1024:.1f} KB)")


if __name__ == "__main__":
    main()
