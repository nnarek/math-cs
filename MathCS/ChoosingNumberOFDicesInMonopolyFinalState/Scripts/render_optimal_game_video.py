#!/usr/bin/env python3
"""
Render an exact, data-driven 720p MP4 video of an optimal-vs-optimal playthrough
of the 28-cell Real-World Monopoly Endgame (seed=13, $2,000 vs $2,000).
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
from monopoly_solver import (
    REAL_WORLD_28_CELLS,
    MonopolyBoard,
    MonopolySolver,
    _gcd_scale,
)


SHORT_NAMES = [
    "GO", "Medit.", "Baltic", "Read. RR", "Oriental", "Vermont", "Conn.",
    "Visit", "St.Char.", "States", "Virginia", "Penn RR", "St.James", "Tenn.",
    "NewYork", "Parking", "Kentuck.", "Indiana", "Illinois", "B&O RR", "Atlantic",
    "Ventnor", "Marvin", "Safe", "Pacific", "N.Carol.", "Park Pl.", "Boardw.",
]


def cell_center_28(idx: int) -> Tuple[float, float]:
    """
    Map cell index 0..27 onto a clean 8x8 square ring perimeter (coordinates in [0, 7] x [0, 7]).
    Corners at 0 (bottom-right), 7 (bottom-left), 14 (top-left), 21 (top-right), clockwise.
    """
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
    """Smoothly interpolate token position along the 28-cell ring over `steps` cells."""
    total_progress = frac * steps
    c_floor = int(math.floor(total_progress))
    if c_floor >= steps:
        return cell_center_28((start_cell + steps) % 28)
    rem = total_progress - c_floor
    x0, y0 = cell_center_28((start_cell + c_floor) % 28)
    x1, y1 = cell_center_28((start_cell + c_floor + 1) % 28)
    return (x0 + rem * (x1 - x0), y0 + rem * (y1 - y0))


def pick_dramatic_game(
    solver: MonopolySolver,
    V: np.ndarray,
    pol: np.ndarray,
    P1, b1, P2, b2,
    raw_penalties: Tuple[int, ...],
    owners: Tuple[int, ...],
    gcd_val: int,
) -> List[Dict]:
    """
    Find a dramatic, back-and-forth optimal-vs-optimal game of 12-18 turns where:
    - Both 1 die and 2 dice are chosen multiple times,
    - Both players pay rent (genuine back-and-forth),
    - Ends cleanly in bankruptcy.
    """
    Q1_all = b1 + P1 @ V
    Q2_all = b2 + P2 @ V

    best_trace = None
    best_score = -1.0

    for gseed in range(1, 300):
        rng = random.Random(gseed)
        p0, p1, m0, t = 0, 0, 20, 0  # $2,000 vs $2,000
        trace: List[Dict] = []
        used_d1, used_d2 = 0, 0
        p0_paid, p1_paid = 0, 0

        for turn_num in range(1, 35):
            idx = solver.state_to_idx(p0, p1, m0, t)
            d = int(pol[idx])
            v_curr = float(V[idx])
            q1 = float(Q1_all[idx])
            q2 = float(Q2_all[idx])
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
                if owners[np0] == 1 and raw_penalties[np0] > 0:
                    rent_paid = raw_penalties[np0]
                    pen_s = rent_paid // gcd_val
                    if m0 <= pen_s:
                        nm0 = 0
                        winner = 1
                    else:
                        nm0 = m0 - pen_s
                        p0_paid += 1
                else:
                    nm0 = m0
                np1 = p1
                nt = 1
            else:
                np1 = (p1 + step) % 28
                landed = np1
                m1 = solver.M - m0
                if owners[np1] == 0 and raw_penalties[np1] > 0:
                    rent_paid = raw_penalties[np1]
                    pen_s = rent_paid // gcd_val
                    if m1 <= pen_s:
                        nm0 = solver.M
                        winner = 0
                    else:
                        nm0 = m0 + pen_s
                        p1_paid += 1
                else:
                    nm0 = m0
                np0 = p0
                nt = 0

            v_next = 1.0 if winner == 0 else (0.0 if winner == 1 else float(V[solver.state_to_idx(np0, np1, nm0, nt)]))
            trace.append({
                "turn_num": turn_num,
                "active": t,
                "prev_p0": prev_p0, "prev_p1": prev_p1, "prev_m0": prev_m0 * gcd_val,
                "next_p0": np0, "next_p1": np1, "next_m0": nm0 * gcd_val,
                "dice": d, "rolls": rolls, "step": step, "landed": landed,
                "rent_paid": rent_paid, "winner": winner,
                "v_before": v_curr, "v_after": v_next, "q1": q1, "q2": q2,
            })
            p0, p1, m0, t = np0, np1, nm0, nt
            if winner is not None:
                break

        if trace[-1]["winner"] is not None and 11 <= len(trace) <= 17:
            if used_d1 >= 4 and used_d2 >= 4 and p0_paid >= 2 and p1_paid >= 2:
                v_vals = [tr["v_before"] for tr in trace]
                swing = max(v_vals) - min(v_vals)
                score = swing + 0.05 * min(used_d1, used_d2)
                if score > best_score:
                    best_score = score
                    best_trace = trace

    assert best_trace is not None, "Failed to find dramatic game trace"
    return best_trace


def draw_frame(
    out_path: Path,
    owners: Tuple[int, ...],
    raw_penalties: Tuple[int, ...],
    p0_xy: Tuple[float, float],
    p1_xy: Tuple[float, float],
    m0_dollars: int,
    v_history: List[float],
    turn_info: Dict,
    phase: str,  # "decide", "move", "land", "victory"
) -> None:
    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor="#0f172a")
    gs = fig.add_gridspec(2, 2, width_ratios=[1.32, 1.0], height_ratios=[0.78, 1.22],
                          left=0.025, right=0.975, top=0.91, bottom=0.055, wspace=0.14, hspace=0.28)

    fig.suptitle(
        "28-Cell Real-World Monopoly Endgame — Optimal vs. Optimal Play (61,152 States)",
        color="#f8fafc", fontsize=14.5, fontweight="bold", y=0.968,
    )

    # --- Left Panel: 28-Cell Monopoly Ring ---
    ax_b = fig.add_subplot(gs[:, 0])
    ax_b.set_facecolor("#0f172a")
    ax_b.set_xlim(-0.68, 7.68)
    ax_b.set_ylim(-0.68, 7.68)
    ax_b.set_aspect("equal")
    ax_b.axis("off")

    landed_cell = turn_info["landed"] if phase in ("land", "victory") else -1

    for i in range(28):
        cx, cy = cell_center_28(i)
        rent = raw_penalties[i]
        own = owners[i]
        if rent == 0:
            fc = "#334155"
            ec = "#64748b"
        elif own == 0:
            fc = "#1e3a5f"
            ec = "#38bdf8"
        else:
            fc = "#5c2b14"
            ec = "#fb923c"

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

    # Center info card inside the ring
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

    # Q1 vs Q2 comparison
    q1, q2 = turn_info["q1"], turn_info["q2"]
    if act == 0:
        q_str = f"P0 Win Prob:   1 Die = {100*q1:.1f}%   |   2 Dice = {100*q2:.1f}%"
    else:
        q_str = f"P1 Win Prob:   1 Die = {100*(1-q1):.1f}%   |   2 Dice = {100*(1-q2):.1f}%"
    ax_b.text(3.5, 3.88, q_str, ha="center", va="center",
              color="#cbd5e1", fontsize=8.8, zorder=3)

    # Roll & Landing Status
    if phase == "decide":
        roll_str = "Evaluating Bellman optimum..."
        sub_str = ""
        sub_col = "#94a3b8"
    else:
        rolls = turn_info["rolls"]
        roll_disp = f"[{rolls[0]}]" if len(rolls) == 1 else f"[{rolls[0]}] + [{rolls[1]}] = {sum(rolls)}"
        roll_str = f"Rolled:  {roll_disp}"
        if phase == "move":
            sub_str = f"Advancing {turn_info['step']} cells..."
            sub_col = "#e2e8f0"
        else:
            cname = REAL_WORLD_28_CELLS[turn_info["landed"]][0]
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

    # Legend inside bottom of center card
    ax_b.text(3.5, 1.22, "Total Money Conserved: $4,000  |  Rent Transfers to Owner  |  m ≤ p = Bankrupt",
              ha="center", va="center", color="#94a3b8", fontsize=7.6, zorder=3)

    # Draw Player Tokens (offset slightly so both are visible when on same cell)
    px0, py0 = p0_xy
    px1, py1 = p1_xy
    dist = math.hypot(px0 - px1, py0 - py1)
    off = 0.16 if dist < 0.25 else 0.0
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

    # --- Top-Right Panel: Cash Balance Bars ---
    ax_m = fig.add_subplot(gs[0, 1])
    ax_m.set_facecolor("#1e293b")
    m1_dollars = 4000 - m0_dollars
    bars = ax_m.barh(["Player 1", "Player 0"], [m1_dollars, m0_dollars],
                     color=["#f97316", "#0ea5e9"], height=0.52, edgecolor="#f8fafc", linewidth=0.9)
    ax_m.set_xlim(0, 4400)
    ax_m.set_title("Live Cash Balances (Conserved Total M = $4,000)", color="#f8fafc", fontsize=11, fontweight="bold", pad=8)
    ax_m.tick_params(colors="#cbd5e1", labelsize=9.5)
    for spine in ax_m.spines.values():
        spine.set_color("#475569")
    ax_m.grid(axis="x", color="#334155", alpha=0.6)
    for bar, val in zip(bars, [m1_dollars, m0_dollars]):
        ax_m.text(val + 70, bar.get_y() + bar.get_height()/2, f"${val:,}",
                  va="center", ha="left", color="#f8fafc", fontsize=10.5, fontweight="bold")

    # --- Bottom-Right Panel: Live Optimal Win Probability V*(s) ---
    ax_v = fig.add_subplot(gs[1, 1])
    ax_v.set_facecolor("#1e293b")
    xs = list(range(len(v_history)))
    ax_v.plot(xs, [100 * v for v in v_history], color="#38bdf8", linewidth=2.4, marker="o", markersize=4.5, label="P0 Win Prob V*(s)")
    ax_v.fill_between(xs, [100 * v for v in v_history], 0, color="#38bdf8", alpha=0.14)
    ax_v.axhline(50, color="#94a3b8", linestyle="--", linewidth=1.1, alpha=0.7)
    ax_v.scatter([xs[-1]], [100 * v_history[-1]], color="#facc15", s=65, zorder=5, edgecolor="#0f172a", linewidth=1.2)
    ax_v.set_ylim(-3, 105)
    ax_v.set_xlim(0, max(14, len(v_history) + 1))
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
    rng = random.Random(13)
    owners = tuple(rng.choice([0, 1]) for _ in REAL_WORLD_28_CELLS)
    raw_penalties = tuple(r for _, r in REAL_WORLD_28_CELLS)
    spens, sm0, sm1, g = _gcd_scale(raw_penalties, 2000, 2000)

    board = MonopolyBoard(spens, owners)
    solver = MonopolySolver(board, sm0 + sm1)
    print("Solving 28-cell real-world board (61,152 states)...")
    P1, b1, P2, b2 = solver._build_action_matrices_float()
    V, pol, _ = solver.solve_value_iteration(tol=1e-9, max_iters=5000)

    trace = pick_dramatic_game(solver, V, pol, P1, b1, P2, b2, raw_penalties, owners, g)
    print(f"Selected dramatic optimal game: {len(trace)} turns, winner = Player {trace[-1]['winner']}")
    for tr in trace:
        print(f"  T{tr['turn_num']:2d} P{tr['active']} opt={tr['dice']}d roll={tr['rolls']} -> {REAL_WORLD_28_CELLS[tr['landed']][0]:14s} rent=${tr['rent_paid']:4d} | m0=${tr['next_m0']:4d} | V*={tr['v_after']:.3f}")

    frames_dir = Path("artifacts/file_generation/ttl=63d/intermediate/video_frames")
    if frames_dir.exists():
        shutil.rmtree(frames_dir)
    frames_dir.mkdir(parents=True, exist_ok=True)

    frame_idx = 0
    v_hist = [trace[0]["v_before"]]

    for tr in trace:
        # 1. Decision pause (14 frames @ 24fps = 0.58s)
        p0_xy = cell_center_28(tr["prev_p0"])
        p1_xy = cell_center_28(tr["prev_p1"])
        for _ in range(14):
            draw_frame(frames_dir / f"frame_{frame_idx:05d}.png", owners, raw_penalties,
                       p0_xy, p1_xy, tr["prev_m0"], v_hist, tr, "decide")
            frame_idx += 1

        # 2. Smooth token movement along ring (16 frames = 0.67s)
        move_frames = 16
        for f in range(1, move_frames + 1):
            frac = f / move_frames
            if tr["active"] == 0:
                cur_p0 = interpolate_ring_pos(tr["prev_p0"], tr["step"], frac)
                cur_p1 = cell_center_28(tr["prev_p1"])
            else:
                cur_p0 = cell_center_28(tr["prev_p0"])
                cur_p1 = interpolate_ring_pos(tr["prev_p1"], tr["step"], frac)
            draw_frame(frames_dir / f"frame_{frame_idx:05d}.png", owners, raw_penalties,
                       cur_p0, cur_p1, tr["prev_m0"], v_hist, tr, "move")
            frame_idx += 1

        # 3. Landing + rent transfer + updated V* (22 frames = 0.92s; 60 frames = 2.5s on victory)
        v_hist = v_hist + [tr["v_after"]]
        end_p0 = cell_center_28(tr["next_p0"])
        end_p1 = cell_center_28(tr["next_p1"])
        hold = 60 if tr["winner"] is not None else 22
        ph = "victory" if tr["winner"] is not None else "land"
        for _ in range(hold):
            draw_frame(frames_dir / f"frame_{frame_idx:05d}.png", owners, raw_penalties,
                       end_p0, end_p1, tr["next_m0"], v_hist, tr, ph)
            frame_idx += 1

    out_mp4 = Path("artifacts/file_generation/ttl=63d/output/real_world_28cell_optimal_game.mp4")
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
