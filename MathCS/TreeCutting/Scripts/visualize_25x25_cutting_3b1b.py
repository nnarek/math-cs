#!/usr/bin/env python3
"""
Generate a 3Blue1Brown / Manim-inspired MP4 animation of the best-known
continuous-time tree-cutting schedule on a 25 x 25 grid (Moore 8-neighborhood,
unlimited exterior workers, max 1 worker per empty cell, exact sequential EDF).

Outputs:
  - tree_cutting_25x25_3b1b.mp4 (H.264 / yuv420p, 24 fps, 1280x720)
  - Optional preview PNG frames if --save-previews is passed.
"""

import argparse
import os
import subprocess
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection, LineCollection

# Manim / 3Blue1Brown-inspired typography & palette
plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "text.color": "#ECECEC",
    "axes.edgecolor": "#CCCCCC",
    "axes.labelcolor": "#CCCCCC",
    "xtick.color": "#AAAAAA",
    "ytick.color": "#AAAAAA",
})

MANIM_BG = "#000000"
MANIM_GREEN = np.array([0x83, 0xC1, 0x67]) / 255.0   # GREEN_C
MANIM_TEAL = np.array([0x5C, 0xD0, 0xB3]) / 255.0    # TEAL_C
MANIM_GOLD = np.array([0xF0, 0xAC, 0x5F]) / 255.0    # GOLD_C
MANIM_YELLOW = np.array([0xFF, 0xFF, 0x00]) / 255.0  # YELLOW
MANIM_BLUE = "#58C4DD"                               # BLUE_C
MANIM_WHITE = "#ECECEC"
MANIM_GRAY = "#888888"

N = 25
DIRS = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]


def rot90(r, c, n=N):
    """90-degree clockwise rotation on {0, ..., n-1}^2 (extends to exterior ring)."""
    return (c, n - 1 - r)


def orbit_cells(r, c, n=N):
    """Distinct cells in the 4-fold rotational orbit of (r, c)."""
    pts = []
    curr = (r, c)
    for _ in range(4):
        if curr not in pts:
            pts.append(curr)
        curr = rot90(curr[0], curr[1], n)
    return pts


def canonical_cell(r, c, n=N):
    """Canonical representative of (r, c) under 4-fold rotational symmetry."""
    return min(orbit_cells(r, c, n))


def initial_vwave_profile(n=N):
    """
    4-sided 7/11 V-wave death-time initialization on {0, ..., n-1}^2.
    For each cell, computes the minimum arrival time across the 4 rotated half-plane
    V-waves (shifted by 10/33 for the 3-neighbor exterior row-1 cut).
    """
    tau_y = 7.0 / 11.0
    tau_x = 4.0 / 11.0
    shift = 2.0 / 11.0
    delta = 10.0 / 33.0
    mid = (n - 1) / 2.0

    def halfplane_time(y, x):
        if x >= 0:
            return tau_y * y + tau_x * x - delta
        return tau_y * y + tau_x * (-x) + shift - delta

    t0 = {}
    for r in range(n):
        for c in range(n):
            vals = [
                halfplane_time(r + 1, c - mid),
                halfplane_time(n - c, r - mid),
                halfplane_time(n - r, mid - c),
                halfplane_time(c + 1, mid - r),
            ]
            t0[(r, c)] = min(vals)
    return t0


def solve_symmetric_25x25_edf(max_iters=30):
    """
    Solve the exact 90-degree rotationally symmetric EDF Linear Program for the
    25 x 25 grid (157 tree orbits: 156 size-4 orbits + 1 center fixed-point orbit),
    initialized from the 4-sided 7/11 V-wave profile, using sparse HiGHS LP.
    """
    interior = [(r, c) for r in range(N) for c in range(N)]
    ext_ring = [
        (r, c)
        for r in range(-1, N + 1)
        for c in range(-1, N + 1)
        if not (0 <= r < N and 0 <= c < N)
    ]

    int_orbits = sorted({canonical_cell(r, c) for r, c in interior})
    ext_orbits = sorted({canonical_cell(r, c) for r, c in ext_ring})
    orb_id = {orb: i for i, orb in enumerate(int_orbits)}
    orb_size = {orb: len(orbit_cells(orb[0], orb[1])) for orb in (int_orbits + ext_orbits)}
    n_orbs = len(int_orbits)

    t_init = initial_vwave_profile(N)
    t_orb = {orb: t_init[orb] for orb in int_orbits}

    best_makespan = float("inf")
    best_solution = None

    for it in range(max_iters):
        worker_reps = ext_orbits + int_orbits
        T_var = n_orbs
        var_idx = n_orbs + 1

        out_edges = {}
        in_edges_by_orb = {i: [] for i in range(n_orbs)}

        for u in worker_reps:
            is_ext = u not in orb_id
            tu = 0.0 if is_ext else t_orb[u]
            su = orb_size[u]
            cands = []
            for dr, dc in DIRS:
                v = (u[0] + dr, u[1] + dc)
                if 0 <= v[0] < N and 0 <= v[1] < N:
                    v_orb = canonical_cell(v[0], v[1])
                    tv = t_orb[v_orb]
                    if is_ext or tv > tu + 1e-12 or (abs(tv - tu) <= 1e-12 and v_orb > u):
                        cands.append((tv, v_orb, v))
            cands.sort(key=lambda x: (x[0], x[1], x[2]))
            out_edges[u] = []
            for tv, v_orb, v in cands:
                v_oid = orb_id[v_orb]
                sv = orb_size[v_orb]
                mult = su / sv
                out_edges[u].append((var_idx, v, v_oid))
                in_edges_by_orb[v_oid].append((var_idx, mult))
                var_idx += 1

        n_vars = var_idx
        c_obj = np.zeros(n_vars)
        c_obj[T_var] = 1.0

        n_rows = 2 * n_orbs
        for u in worker_reps:
            edges = out_edges[u]
            is_ext = u not in orb_id
            for k in range(len(edges)):
                n_rows += 1
                if k == 0 and not is_ext:
                    n_rows += 1
                elif k > 0 and edges[k - 1][2] != edges[k][2]:
                    n_rows += 1

        A_ub = lil_matrix((n_rows, n_vars), dtype=np.float64)
        b_ub = np.zeros(n_rows, dtype=np.float64)
        row = 0

        for i in range(n_orbs):
            A_ub[row, i] = 1.0
            A_ub[row, T_var] = -1.0
            row += 1

        for i in range(n_orbs):
            for idx, mult in in_edges_by_orb[i]:
                A_ub[row, idx] -= mult
            b_ub[row] = -1.0
            row += 1

        for u in worker_reps:
            edges = out_edges[u]
            is_ext = u not in orb_id
            u_oid = None if is_ext else orb_id[u]
            for k in range(len(edges)):
                _, _, v_oid = edges[k]
                for j in range(k + 1):
                    A_ub[row, edges[j][0]] = 1.0
                A_ub[row, v_oid] = -1.0
                if not is_ext:
                    A_ub[row, u_oid] = 1.0
                row += 1

                if k == 0 and not is_ext:
                    A_ub[row, u_oid] = 1.0
                    A_ub[row, v_oid] = -1.0
                    row += 1
                elif k > 0:
                    prev_oid = edges[k - 1][2]
                    if prev_oid != v_oid:
                        A_ub[row, prev_oid] = 1.0
                        A_ub[row, v_oid] = -1.0
                        row += 1

        res = linprog(
            c_obj,
            A_ub=A_ub.tocsc(),
            b_ub=b_ub,
            bounds=(0, None),
            method="highs",
        )
        if not res.success:
            raise RuntimeError(f"LP failed at iteration {it}: {res.message}")

        x_sol = res.x
        makespan = float(x_sol[T_var])
        t_new = {orb: float(x_sol[orb_id[orb]]) for orb in int_orbits}

        if makespan < best_makespan - 1e-11:
            best_makespan = makespan
            death_times = {}
            for r, c in interior:
                death_times[(r, c)] = t_new[canonical_cell(r, c)]

            edge_work = {}
            for u in worker_reps:
                su = orb_size[u]
                for idx, v, _ in out_edges[u]:
                    w = float(x_sol[idx])
                    if w > 1e-10:
                        cu, cv = u, v
                        seen = set()
                        for _ in range(su):
                            if (cu, cv) not in seen:
                                seen.add((cu, cv))
                                edge_work[(cu, cv)] = edge_work.get((cu, cv), 0.0) + w
                            cu = rot90(cu[0], cu[1])
                            cv = rot90(cv[0], cv[1])
            best_solution = (makespan, death_times, edge_work)

        max_diff = max(abs(t_new[orb] - t_orb[orb]) for orb in int_orbits)
        t_orb = t_new
        if max_diff < 1e-9:
            break

    return best_solution


def build_edf_intervals(death_times, edge_work):
    """Reconstruct exact sequential EDF cutting intervals [a, b] and verify all constraints."""
    by_worker = {}
    for (u, v), w in edge_work.items():
        if w > 1e-10:
            by_worker.setdefault(u, []).append((death_times[v], v, w))

    intervals = []
    tree_total = {v: 0.0 for v in death_times}

    for u, targets in by_worker.items():
        tu = death_times.get(u, 0.0)
        targets.sort(key=lambda x: (x[0], x[1]))
        cur = tu
        for tv, v, w in targets:
            start = cur
            end = cur + w
            assert start >= tu - 1e-7, f"Worker {u} started early: {start} < {tu}"
            assert end <= tv + 1e-7, f"Worker {u} missed deadline for {v}: {end} > {tv}"
            intervals.append((u, v, start, end))
            tree_total[v] += w
            cur = end

    for v, tot in tree_total.items():
        assert abs(tot - 1.0) < 1e-6, f"Tree {v} total work = {tot} != 1"

    return intervals


def square_poly(cx, cy, half):
    return [
        (cx - half, cy - half),
        (cx + half, cy - half),
        (cx + half, cy + half),
        (cx - half, cy + half),
    ]


def render_video(makespan, death_times, intervals, output_mp4, fps=24, duration_sec=14.0, save_previews=False):
    """Render a minimal 3Blue1Brown / Manim-style 1280x720 H.264 MP4 animation."""
    tree_intervals = {v: [] for v in death_times}
    for u, v, a, b in intervals:
        tree_intervals[v].append((a, b))

    all_deaths = sorted(death_times.values())
    n_cut_frames = int(round(fps * duration_sec))
    n_intro_frames = int(round(fps * 0.7))
    n_outro_frames = int(round(fps * 1.8))

    time_samples = (
        [0.0] * n_intro_frames
        + list(np.linspace(0.0, makespan, n_cut_frames))
        + [makespan] * n_outro_frames
    )

    curve_t = np.linspace(0.0, makespan, 320)
    curve_cleared = [sum(1 for td in all_deaths if td <= t + 1e-9) for t in curve_t]

    fig = plt.figure(figsize=(12.8, 7.2), dpi=100, facecolor=MANIM_BG)

    # Left: clean square grid occupying generous space
    ax_grid = fig.add_axes([0.03, 0.04, 0.56, 0.92], facecolor=MANIM_BG)
    # Right: minimalist mathematical text + Manim-style axes plot
    ax_info = fig.add_axes([0.62, 0.04, 0.35, 0.92], facecolor=MANIM_BG)
    ax_curve = fig.add_axes([0.655, 0.21, 0.295, 0.24], facecolor=MANIM_BG)

    # --- Static setup for ax_grid (pure black + faint lattice hairlines) ---
    ax_grid.set_xlim(-1.6, N + 0.6)
    ax_grid.set_ylim(N + 0.6, -1.6)
    ax_grid.set_aspect("equal")
    ax_grid.axis("off")

    # Faint lattice lines for the 25x25 square
    grid_lines = []
    for k in range(N + 1):
        grid_lines.append([(k - 0.5, -0.5), (k - 0.5, N - 0.5)])
        grid_lines.append([(-0.5, k - 0.5), (N - 0.5, k - 0.5)])
    ax_grid.add_collection(LineCollection(grid_lines, colors="#1F1F1F", linewidths=0.55, zorder=1))

    # Subtle outer boundary of the 25x25 forest
    border_lines = [
        [(-0.5, -0.5), (N - 0.5, -0.5)],
        [(N - 0.5, -0.5), (N - 0.5, N - 0.5)],
        [(N - 0.5, N - 0.5), (-0.5, N - 0.5)],
        [(-0.5, N - 0.5), (-0.5, -0.5)],
    ]
    ax_grid.add_collection(LineCollection(border_lines, colors="#444444", linewidths=0.9, zorder=2))

    # Dynamic artists
    tree_col = PolyCollection([], zorder=3)
    ax_grid.add_collection(tree_col)
    beam_col = LineCollection([], colors="#FFFF66", linewidths=1.05, alpha=0.82, capstyle="round", zorder=4)
    ax_grid.add_collection(beam_col)
    worker_scat = ax_grid.scatter([], [], s=24, facecolor=MANIM_BLUE, edgecolor="none", zorder=5)

    # --- Static setup for ax_info (pure Manim math typography, zero boxes) ---
    ax_info.set_xlim(0, 1)
    ax_info.set_ylim(0, 1)
    ax_info.axis("off")

    ax_info.text(
        0.02, 0.94,
        r"$25 \times 25\ \mathrm{Tree\text{-}Cutting}$",
        color=MANIM_WHITE, fontsize=22, va="top"
    )
    ax_info.text(
        0.02, 0.865,
        "Exact 4-fold symmetric EDF schedule",
        color=MANIM_GRAY, fontsize=11.5, va="top"
    )
    # Thin Manim horizontal rule under title
    ax_info.plot([0.02, 0.94], [0.825, 0.825], color="#333333", linewidth=0.9)

    txt_time = ax_info.text(0.02, 0.755, "", color=MANIM_BLUE, fontsize=17.5, va="top")
    txt_cleared = ax_info.text(0.02, 0.675, "", color="#83C167", fontsize=15.5, va="top")
    txt_workers = ax_info.text(0.02, 0.605, "", color="#F0AC5F", fontsize=14.5, va="top")
    ax_info.text(
        0.02, 0.535,
        rf"$T / n = {makespan / N:.5f}$   " + r"$(\mathrm{vs.}\ \frac{7}{22} \approx 0.31818)$",
        color="#BBBBBB", fontsize=12.0, va="top"
    )

    # Minimal bottom legend (inline math style, no cards)
    ly = 0.085
    ax_info.scatter([0.04], [ly], s=55, marker="s", facecolor="#83C167", edgecolor="none")
    ax_info.text(0.09, ly, "Uncut tree", color="#CCCCCC", fontsize=10.5, va="center")

    ax_info.scatter([0.50], [ly], s=55, marker="s", facecolor="#F0AC5F", edgecolor="#FFFF66", linewidth=0.8)
    ax_info.text(0.55, ly, "Being cut", color="#CCCCCC", fontsize=10.5, va="center")

    ax_info.scatter([0.04], [ly - 0.055], s=32, facecolor=MANIM_BLUE, edgecolor="none")
    ax_info.plot([0.065, 0.115], [ly - 0.055, ly - 0.055], color="#FFFF66", linewidth=1.3)
    ax_info.text(0.145, ly - 0.055, "Active worker & cut", color="#CCCCCC", fontsize=10.5, va="center")

    # --- Static setup for ax_curve (clean Manim axes) ---
    ax_curve.plot(curve_t, curve_cleared, color=MANIM_BLUE, linewidth=1.8)
    ax_curve.fill_between(curve_t, curve_cleared, color=MANIM_BLUE, alpha=0.10)
    vline = ax_curve.axvline(0.0, color="#FFFF66", linestyle="--", linewidth=1.0, alpha=0.75)
    cursor_pt = ax_curve.scatter([0.0], [0], color="#FFFF66", s=28, zorder=5)
    ax_curve.set_xlim(0, makespan * 1.03)
    ax_curve.set_ylim(0, N * N * 1.06)
    ax_curve.set_xlabel(r"$t$", color="#CCCCCC", fontsize=12)
    ax_curve.set_ylabel(r"$\mathrm{Cleared}$", color="#CCCCCC", fontsize=10.5)
    ax_curve.tick_params(colors="#999999", labelsize=8.5, length=3)
    ax_curve.spines["top"].set_visible(False)
    ax_curve.spines["right"].set_visible(False)
    ax_curve.spines["bottom"].set_color("#666666")
    ax_curve.spines["left"].set_color("#666666")
    ax_curve.spines["bottom"].set_linewidth(0.9)
    ax_curve.spines["left"].set_linewidth(0.9)
    # Subtle Manim axis arrowheads
    ax_curve.plot(1, 0, ">", color="#666666", markersize=4, transform=ax_curve.get_yaxis_transform(), clip_on=False)
    ax_curve.plot(0, 1, "^", color="#666666", markersize=4, transform=ax_curve.get_xaxis_transform(), clip_on=False)

    ffmpeg_cmd = [
        "ffmpeg",
        "-y",
        "-f", "rawvideo",
        "-vcodec", "rawvideo",
        "-s", "1280x720",
        "-pix_fmt", "rgba",
        "-r", str(fps),
        "-i", "-",
        "-an",
        "-vcodec", "libx264",
        "-pix_fmt", "yuv420p",
        "-crf", "19",
        "-preset", "fast",
        "-movflags", "+faststart",
        output_mp4,
    ]
    proc = subprocess.Popen(ffmpeg_cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)

    preview_indices = {
        n_intro_frames + int(0.25 * n_cut_frames),
        n_intro_frames + int(0.55 * n_cut_frames),
        n_intro_frames + int(0.84 * n_cut_frames),
    }

    for frame_idx, t in enumerate(time_samples):
        active_segs = []
        active_workers = set()
        being_cut = set()
        for u, v, a, b in intervals:
            if a <= t < b - 1e-12:
                active_segs.append([(u[1], u[0]), (v[1], v[0])])
                active_workers.add(u)
                being_cut.add(v)

        tree_polys = []
        tree_fcs = []
        tree_ecs = []
        tree_lws = []
        trees_cleared = 0

        for r in range(N):
            for c in range(N):
                v = (r, c)
                tv = death_times[v]
                if t >= tv - 1e-9:
                    trees_cleared += 1
                else:
                    done = 0.0
                    for a, b in tree_intervals[v]:
                        if t > a:
                            done += min(t, b) - a
                    rem = max(0.0, min(1.0, 1.0 - done))
                    half = 0.13 + 0.28 * (rem ** 0.55)
                    tree_polys.append(square_poly(c, r, half))
                    if v in being_cut:
                        # Smooth interpolation from Manim GREEN_C -> GOLD_C -> YELLOW
                        rgb = rem * MANIM_GREEN + (1.0 - rem) * MANIM_GOLD
                        tree_fcs.append((rgb[0], rgb[1], rgb[2], 0.35 + 0.65 * rem))
                        tree_ecs.append("#FFFF66")
                        tree_lws.append(0.85)
                    else:
                        tree_fcs.append((MANIM_GREEN[0], MANIM_GREEN[1], MANIM_GREEN[2], 0.78))
                        tree_ecs.append((MANIM_GREEN[0], MANIM_GREEN[1], MANIM_GREEN[2], 0.95))
                        tree_lws.append(0.45)

        tree_col.set_verts(tree_polys)
        tree_col.set_facecolor(tree_fcs)
        tree_col.set_edgecolor(tree_ecs)
        tree_col.set_linewidth(tree_lws)

        beam_col.set_segments(active_segs)
        if active_workers:
            w_arr = np.array([(u[1], u[0]) for u in active_workers], dtype=np.float64)
            worker_scat.set_offsets(w_arr)
        else:
            worker_scat.set_offsets(np.empty((0, 2)))

        txt_time.set_text(rf"$t = {t:.3f}\ /\ {makespan:.3f}$")
        txt_cleared.set_text(rf"$\mathrm{{Cleared}} = {trees_cleared}\ /\ {N * N}$")
        txt_workers.set_text(rf"$\mathrm{{Workers}} = {len(active_workers)}$")

        vline.set_xdata([t, t])
        cursor_pt.set_offsets([[t, trees_cleared]])

        fig.canvas.draw()
        buf = np.asarray(fig.canvas.buffer_rgba())
        proc.stdin.write(buf.tobytes())

        if save_previews and frame_idx in preview_indices:
            preview_path = os.path.splitext(output_mp4)[0] + f"_preview_{frame_idx}.png"
            fig.savefig(preview_path, dpi=100, facecolor=MANIM_BG)

    proc.stdin.close()
    stderr_out = proc.stderr.read().decode("utf-8", errors="ignore")
    ret = proc.wait()
    plt.close(fig)
    if ret != 0:
        raise RuntimeError(f"ffmpeg failed (exit {ret}): {stderr_out}")


def main():
    parser = argparse.ArgumentParser(description="3Blue1Brown-style 25x25 tree-cutting animation.")
    parser.add_argument("--output", default="tree_cutting_25x25_3b1b.mp4", help="Output MP4 path")
    parser.add_argument("--fps", type=int, default=24, help="Frames per second")
    parser.add_argument("--duration", type=float, default=14.0, help="Cutting phase duration in seconds")
    parser.add_argument("--save-previews", action="store_true", help="Save sample PNG frames for inspection")
    args = parser.parse_args()

    t0 = time.time()
    makespan, death_times, edge_work = solve_symmetric_25x25_edf()
    intervals = build_edf_intervals(death_times, edge_work)
    t_solve = time.time() - t0
    vwave_ub = (7.0 / 22.0) * N - (17.0 / 66.0)
    print(f"Solved 25x25 4-fold symmetric EDF schedule in {t_solve:.2f}s:")
    print(f"  Makespan T(25x25) = {makespan:.6f}  (4-sided 7/11 V-wave bound = 254/33 = {vwave_ub:.6f})")
    print(f"  Active directed worker->tree intervals = {len(intervals)}")
    print("  All EDF capacity & tree-completion constraints verified (< 1e-6).")

    t1 = time.time()
    render_video(
        makespan,
        death_times,
        intervals,
        args.output,
        fps=args.fps,
        duration_sec=args.duration,
        save_previews=args.save_previews,
    )
    t_render = time.time() - t1
    size_kb = os.path.getsize(args.output) / 1024.0
    print(f"Rendered {args.output} ({size_kb:.1f} KB) in {t_render:.2f}s.")


if __name__ == "__main__":
    main()
