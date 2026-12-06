#!/usr/bin/env python3
"""
Visualization and Numerical Verification for the Optimal Butter-Cutting Problem
(MathCS.ButterCuts)

Generates publication-quality 2D top-down and 3D cutaway diagrams comparing
optimal linear (straight-line) cuts vs. optimal curved (Plateau minimal-surface)
cuts for a 1 x 2 x 4 rectangular butter block (a = 4, b = 2, c = 1, V = 8).

Outputs (saved to output_dir):
  1. butter_1x2x4_n4_comparison.png  -- n = 4: Grid (6.000) vs Straight-Y (5.873) vs Curved Plateau (5.826)
  2. butter_1x2x4_n8_comparison.png  -- n = 8: Unit-Cube Grid (10.000) vs Curved Plateau Twin Double-Y (9.902)
  3. butter_1x2x4_3d_and_scaling.png -- n = 2 global optimum, 3D Corner Octant vs Cube, & Large-n Scaling
"""

import math
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Rectangle
from mpl_toolkits.mplot3d.art3d import Poly3DCollection


BUTTER_FILL = "#FFF4C2"
BUTTER_EDGE = "#B8860B"
PIECE_COLORS_4 = ["#FFE699", "#FFD966", "#FFF2CC", "#F9CB9C"]
PIECE_COLORS_8 = [
    "#FFE699", "#FFD966", "#FFF2CC", "#F9CB9C",
    "#FCE5CD", "#F6E2A8", "#FDE9B2", "#F4C78D",
]
LINEAR_COLOR = "#1F4E79"
STRAIGHT_Y_COLOR = "#2E7D32"
CURVED_COLOR = "#C62828"


def verify_all_formulas():
    """Verify exact area and cut-length formulas for the 1 x 2 x 4 butter block."""
    a, b, c = 4.0, 2.0, 1.0
    assert a * b * c == 8.0

    # n = 4 curved double-Y (phi = pi/6, R = 2)
    phi4 = math.pi / 6.0
    R4 = 1.0 / math.sin(phi4)  # 2.0
    d4 = 1.0 + math.sqrt(3.0) / 2.0 - math.pi / 3.0
    S4_curved = 2.0 + math.sqrt(3.0) + 2.0 * math.pi / 3.0
    ys = np.linspace(0.0, 1.0, 50000)
    cx4 = (2.0 - d4) + R4 * math.cos(phi4)
    xs4 = cx4 - np.sqrt(R4**2 - ys**2)
    area_left_4 = 2.0 * np.trapezoid(xs4, ys)
    assert abs(area_left_4 - 2.0) < 1e-6, f"n=4 left area mismatch: {area_left_4}"
    assert abs((2.0 * d4 + 4.0 * R4 * phi4) - S4_curved) < 1e-12

    # n = 8 curved twin diagonal double-Y (phi = pi/12)
    phi8 = math.pi / 12.0
    c_coeff = 1.0 - 1.0 / math.tan(phi8) + phi8 / (math.sin(phi8) ** 2)
    s8 = 1.0 / math.sqrt(c_coeff)
    d8 = 1.0 - s8
    R8 = s8 / math.sin(phi8)
    L_2x2 = 2.0 * math.sqrt(2.0) * d8 + 4.0 * R8 * phi8
    S8_curved = 2.0 + 2.0 * L_2x2
    ys8 = np.linspace(0.0, s8, 50000)
    cx8 = s8 - R8 * math.cos(phi8)
    xs8 = cx8 + np.sqrt(R8**2 - ys8**2)
    area_bl_8 = 2.0 * np.trapezoid(xs8, ys8) - s8**2
    assert abs(area_bl_8 - 1.0) < 1e-6, f"n=8 BL area mismatch: {area_bl_8}"

    # 3D corner eighth-sphere vs corner cube
    octant_coeff = (9.0 * math.pi / 2.0) ** (1.0 / 3.0)
    assert octant_coeff < 3.0

    print("=== Verified 1 x 2 x 4 Butter Cut Metrics ===")
    print("n = 2: Linear = 2.000000 | Curved (global opt) = 2.000000")
    print(f"n = 4: Grid = 6.000000 | Straight-Y = {2+math.sqrt(15):.6f} | Curved Plateau = {S4_curved:.6f} (area check: {area_left_4:.8f})")
    print(f"n = 8: Unit-Cube Grid = 10.000000 | Curved Twin Double-Y = {S8_curved:.6f} (area check: {area_bl_8:.8f})")
    print(f"3D Corner Piece: Cube = 3.000000*v^(2/3) | Eighth-Sphere = {octant_coeff:.6f}*v^(2/3) ({(1-octant_coeff/3)*100:.2f}% savings)")


def draw_3d_box_wireframe(ax, a, b, c, color=BUTTER_EDGE, alpha=0.14):
    verts = np.array([
        [0, 0, 0], [a, 0, 0], [a, b, 0], [0, b, 0],
        [0, 0, c], [a, 0, c], [a, b, c], [0, b, c],
    ])
    faces = [
        [verts[0], verts[1], verts[2], verts[3]],
        [verts[4], verts[5], verts[6], verts[7]],
        [verts[0], verts[1], verts[5], verts[4]],
        [verts[2], verts[3], verts[7], verts[6]],
        [verts[1], verts[2], verts[6], verts[5]],
        [verts[4], verts[7], verts[3], verts[0]],
    ]
    poly = Poly3DCollection(faces, facecolors=BUTTER_FILL, edgecolors=color,
                            linewidths=1.1, alpha=alpha)
    ax.add_collection3d(poly)


def add_vertical_ribbon_3d(ax, xs, ys, c=1.0, color=CURVED_COLOR, alpha=0.55):
    n = len(xs)
    quads = []
    for i in range(n - 1):
        quads.append([
            [xs[i], ys[i], 0.0],
            [xs[i + 1], ys[i + 1], 0.0],
            [xs[i + 1], ys[i + 1], c],
            [xs[i], ys[i], c],
        ])
    poly = Poly3DCollection(quads, facecolors=color, edgecolors="none", alpha=alpha)
    ax.add_collection3d(poly)
    ax.plot(xs, ys, np.full_like(xs, c), color=color, linewidth=2.2)
    ax.plot(xs, ys, np.zeros_like(xs), color=color, linewidth=1.2, alpha=0.7)


def style_3d_butter_ax(ax, a=4.0, b=2.0, c=1.0, title=""):
    ax.set_xlim(0, a)
    ax.set_ylim(0, b)
    ax.set_zlim(0, c)
    ax.set_box_aspect((a, b, c))
    ax.view_init(elev=27, azim=-58)
    ax.set_xlabel("x (length = 4)", fontsize=8.5, labelpad=4)
    ax.set_ylabel("y (width = 2)", fontsize=8.5, labelpad=2)
    ax.set_zlabel("z (1)", fontsize=8.5, labelpad=0)
    ax.set_xticks([0, 1, 2, 3, 4])
    ax.set_yticks([0, 1, 2])
    ax.set_zticks([0, 1])
    ax.tick_params(labelsize=7.5)
    ax.set_title(title, fontsize=10.5, fontweight="bold", pad=8)


def plot_n4_comparison(out_path):
    """Figure 1: n = 4 on 1 x 2 x 4 butter (top row: 2D top-down, bottom row: 3D cutaway)."""
    fig = plt.figure(figsize=(15.5, 8.2), dpi=200)
    fig.patch.set_facecolor("white")

    d_sy = 1.0 - 1.0 / (2.0 * math.sqrt(15.0))
    S_sy = 2.0 + math.sqrt(15.0)

    phi = math.pi / 6.0
    R = 2.0
    d_c = 1.0 + math.sqrt(3.0) / 2.0 - math.pi / 3.0
    S_c = 2.0 + math.sqrt(3.0) + 2.0 * math.pi / 3.0

    # Panel A: Axis-aligned grid (2,2,1)
    ax1 = fig.add_subplot(2, 3, 1)
    ax1.add_patch(Rectangle((0, 0), 2, 1, facecolor=PIECE_COLORS_4[0], edgecolor="none"))
    ax1.add_patch(Rectangle((2, 0), 2, 1, facecolor=PIECE_COLORS_4[1], edgecolor="none"))
    ax1.add_patch(Rectangle((0, 1), 2, 1, facecolor=PIECE_COLORS_4[2], edgecolor="none"))
    ax1.add_patch(Rectangle((2, 1), 2, 1, facecolor=PIECE_COLORS_4[3], edgecolor="none"))
    ax1.add_patch(Rectangle((0, 0), 4, 2, facecolor="none", edgecolor=BUTTER_EDGE, linewidth=2.5))
    ax1.plot([2, 2], [0, 2], color=LINEAR_COLOR, linewidth=2.8)
    ax1.plot([0, 4], [1, 1], color=LINEAR_COLOR, linewidth=2.8)
    ax1.plot(2, 1, "o", color=LINEAR_COLOR, markersize=6)
    ax1.annotate("90° cross\n(unstable)", xy=(2, 1), xytext=(2.18, 1.48),
                 fontsize=8.2, color=LINEAR_COLOR, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=LINEAR_COLOR, lw=1.2))
    for cx, cy, lbl in [(1, 0.5, "V=2"), (3, 0.5, "V=2"), (1, 1.5, "V=2"), (3.35, 1.5, "V=2")]:
        ax1.text(cx, cy, lbl, ha="center", va="center", fontsize=9, color="#5C4000")
    ax1.set_title("Linear Axis-Aligned Grid (2×2×1)\nCut Area S = 6.0000", fontsize=10.5, fontweight="bold")

    # Panel B: Non-grid straight double-Y
    ax2 = fig.add_subplot(2, 3, 2)
    xL, xR = 2.0 - d_sy, 2.0 + d_sy
    xbL, xbR = d_sy, 4.0 - d_sy
    poly_left = [(0, 0), (xbL, 0), (xL, 1), (xbL, 2), (0, 2)]
    poly_right = [(4, 0), (xbR, 0), (xR, 1), (xbR, 2), (4, 2)]
    poly_bot = [(xbL, 0), (xbR, 0), (xR, 1), (xL, 1)]
    poly_top = [(xbL, 2), (xbR, 2), (xR, 1), (xL, 1)]
    for poly, col in zip([poly_left, poly_right, poly_bot, poly_top], PIECE_COLORS_4):
        ax2.add_patch(Polygon(poly, facecolor=col, edgecolor="none"))
    ax2.add_patch(Rectangle((0, 0), 4, 2, facecolor="none", edgecolor=BUTTER_EDGE, linewidth=2.5))
    ax2.plot([xL, xR], [1, 1], color=STRAIGHT_Y_COLOR, linewidth=2.8)
    for (p0, p1) in [((xL, 1), (xbL, 0)), ((xL, 1), (xbL, 2)),
                     ((xR, 1), (xbR, 0)), ((xR, 1), (xbR, 2))]:
        ax2.plot([p0[0], p1[0]], [p0[1], p1[1]], color=STRAIGHT_Y_COLOR, linewidth=2.8)
    ax2.plot([xL, xR], [1, 1], "o", color=STRAIGHT_Y_COLOR, markersize=5.5)
    for cx, cy in [(0.55, 1.0), (3.45, 1.0), (2.0, 0.45), (2.0, 1.55)]:
        ax2.text(cx, cy, "V=2", ha="center", va="center", fontsize=9, color="#5C4000")
    ax2.set_title(f"Best Straight Double-Y Cut\nS = 2 + √15 ≈ {S_sy:.4f} (−2.12%)", fontsize=10.5, fontweight="bold")

    # Panel C: Optimal Curved Plateau Double-Y
    ax3 = fig.add_subplot(2, 3, 3)
    xLc, xRc = 2.0 - d_c, 2.0 + d_c
    ys_bot = np.linspace(0.0, 1.0, 120)
    ys_top = np.linspace(1.0, 2.0, 120)
    cx_L = xLc + R * math.cos(phi)
    xs_L_bot = cx_L - np.sqrt(R**2 - ys_bot**2)
    xs_L_top = cx_L - np.sqrt(R**2 - (2.0 - ys_top)**2)
    xs_R_bot = 4.0 - xs_L_bot
    xs_R_top = 4.0 - xs_L_top

    pts_left = [(0, 0)] + list(zip(xs_L_bot, ys_bot)) + list(zip(xs_L_top, ys_top)) + [(0, 2)]
    pts_right = [(4, 0)] + list(zip(xs_R_bot, ys_bot)) + list(zip(xs_R_top, ys_top)) + [(4, 2)]
    pts_bot = list(zip(xs_L_bot, ys_bot)) + list(zip(xs_R_bot[::-1], ys_bot[::-1]))
    pts_top = list(zip(xs_L_top, ys_top)) + list(zip(xs_R_top[::-1], ys_top[::-1]))
    for poly, col in zip([pts_left, pts_right, pts_bot, pts_top], PIECE_COLORS_4):
        ax3.add_patch(Polygon(poly, facecolor=col, edgecolor="none"))
    ax3.add_patch(Rectangle((0, 0), 4, 2, facecolor="none", edgecolor=BUTTER_EDGE, linewidth=2.5))
    ax3.plot([xLc, xRc], [1, 1], color=CURVED_COLOR, linewidth=2.8)
    ax3.plot(xs_L_bot, ys_bot, color=CURVED_COLOR, linewidth=2.8)
    ax3.plot(xs_L_top, ys_top, color=CURVED_COLOR, linewidth=2.8)
    ax3.plot(xs_R_bot, ys_bot, color=CURVED_COLOR, linewidth=2.8)
    ax3.plot(xs_R_top, ys_top, color=CURVED_COLOR, linewidth=2.8)
    ax3.plot([xLc, xRc], [1, 1], "o", color=CURVED_COLOR, markersize=5.5)
    ax3.annotate("120° Plateau\njunction", xy=(xLc, 1), xytext=(1.22, 1.46),
                 fontsize=8.0, color=CURVED_COLOR, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=CURVED_COLOR, lw=1.2))
    ax3.annotate("90° wall hit\n(R = 2, 30° arc)", xy=(xs_R_bot[0], 0.02), xytext=(2.15, 0.25),
                 fontsize=7.8, color=CURVED_COLOR,
                 arrowprops=dict(arrowstyle="->", color=CURVED_COLOR, lw=1.1))
    for cx, cy in [(0.48, 1.0), (3.52, 1.0), (1.75, 0.58), (2.42, 1.55)]:
        ax3.text(cx, cy, "V=2", ha="center", va="center", fontsize=9, color="#5C4000")
    ax3.set_title(f"Optimal Curved Plateau Cut\nS = 2 + √3 + 2π/3 ≈ {S_c:.4f} (−2.89%)",
                  fontsize=10.5, fontweight="bold", color=CURVED_COLOR)

    for ax in (ax1, ax2, ax3):
        ax.set_xlim(-0.15, 4.15)
        ax.set_ylim(-0.15, 2.15)
        ax.set_aspect("equal")
        ax.set_xlabel("x", fontsize=9)
        ax.set_ylabel("y", fontsize=9)
        ax.grid(True, linestyle=":", alpha=0.35)

    # Bottom row: 3D Cutaway Views
    ax4 = fig.add_subplot(2, 3, 4, projection="3d")
    draw_3d_box_wireframe(ax4, 4, 2, 1)
    add_vertical_ribbon_3d(ax4, np.array([2.0, 2.0]), np.array([0.0, 2.0]), 1.0, LINEAR_COLOR, 0.50)
    add_vertical_ribbon_3d(ax4, np.array([0.0, 4.0]), np.array([1.0, 1.0]), 1.0, LINEAR_COLOR, 0.45)
    style_3d_butter_ax(ax4, title="3D View: Linear Grid (S = 6.000)")

    ax5 = fig.add_subplot(2, 3, 5, projection="3d")
    draw_3d_box_wireframe(ax5, 4, 2, 1)
    add_vertical_ribbon_3d(ax5, np.array([xL, xR]), np.array([1.0, 1.0]), 1.0, STRAIGHT_Y_COLOR, 0.52)
    for (p0, p1) in [((xL, 1), (xbL, 0)), ((xL, 1), (xbL, 2)),
                     ((xR, 1), (xbR, 0)), ((xR, 1), (xbR, 2))]:
        add_vertical_ribbon_3d(ax5, np.array([p0[0], p1[0]]), np.array([p0[1], p1[1]]), 1.0, STRAIGHT_Y_COLOR, 0.48)
    style_3d_butter_ax(ax5, title=f"3D View: Straight Double-Y (S = {S_sy:.3f})")

    ax6 = fig.add_subplot(2, 3, 6, projection="3d")
    draw_3d_box_wireframe(ax6, 4, 2, 1)
    add_vertical_ribbon_3d(ax6, np.array([xLc, xRc]), np.array([1.0, 1.0]), 1.0, CURVED_COLOR, 0.55)
    add_vertical_ribbon_3d(ax6, xs_L_bot[::4], ys_bot[::4], 1.0, CURVED_COLOR, 0.50)
    add_vertical_ribbon_3d(ax6, xs_L_top[::4], ys_top[::4], 1.0, CURVED_COLOR, 0.50)
    add_vertical_ribbon_3d(ax6, xs_R_bot[::4], ys_bot[::4], 1.0, CURVED_COLOR, 0.50)
    add_vertical_ribbon_3d(ax6, xs_R_top[::4], ys_top[::4], 1.0, CURVED_COLOR, 0.50)
    style_3d_butter_ax(ax6, title=f"3D View: Curved Plateau (S = {S_c:.3f})")

    fig.suptitle("1 × 2 × 4 Butter Block Divided into n = 4 Equal Pieces (v = 2 each)",
                 fontsize=13.5, fontweight="bold", y=0.98)
    plt.tight_layout(rect=[0, 0, 1, 0.94])
    plt.savefig(out_path, dpi=200, bbox_inches="tight")
    plt.close(fig)


def plot_n8_comparison(out_path):
    """Figure 2: n = 8 on 1 x 2 x 4 butter: Exact AM-GM Unit-Cube Grid (10.0) vs Curved Twin Double-Y (9.902)."""
    fig = plt.figure(figsize=(13.5, 8.2), dpi=200)
    fig.patch.set_facecolor("white")

    phi = math.pi / 12.0
    c_coeff = 1.0 - 1.0 / math.tan(phi) + phi / (math.sin(phi) ** 2)
    s = 1.0 / math.sqrt(c_coeff)
    d = 1.0 - s
    R = s / math.sin(phi)
    L_2x2 = 2.0 * math.sqrt(2.0) * d + 4.0 * R * phi
    S_curved = 2.0 + 2.0 * L_2x2

    ax1 = fig.add_subplot(2, 2, 1)
    idx = 0
    for i in range(4):
        for j in range(2):
            ax1.add_patch(Rectangle((i, j), 1, 1, facecolor=PIECE_COLORS_8[idx], edgecolor="none"))
            ax1.text(i + 0.5, j + 0.5, "1×1×1\nV=1", ha="center", va="center", fontsize=8.5, color="#5C4000")
            idx += 1
    ax1.add_patch(Rectangle((0, 0), 4, 2, facecolor="none", edgecolor=BUTTER_EDGE, linewidth=2.5))
    for x in [1, 2, 3]:
        ax1.plot([x, x], [0, 2], color=LINEAR_COLOR, linewidth=2.6)
    ax1.plot([0, 4], [1, 1], color=LINEAR_COLOR, linewidth=2.6)
    ax1.plot([1, 2, 3], [1, 1, 1], "o", color=LINEAR_COLOR, markersize=5.5)
    ax1.set_title("Optimal Linear Grid (4×2×1 Unit Cubes)\nExact AM–GM Bound: S = 10.0000", fontsize=10.8, fontweight="bold")

    ax2 = fig.add_subplot(2, 2, 2)
    ax2.add_patch(Rectangle((0, 0), 4, 2, facecolor=BUTTER_FILL, edgecolor="none"))

    def build_2x2_arcs(x_shift):
        ys_a = np.linspace(0.0, s, 80)
        cx = s - R * math.cos(phi)
        xs_bot = cx + np.sqrt(R**2 - ys_a**2)
        a1 = (x_shift + xs_bot, ys_a)
        a2 = (x_shift + ys_a, xs_bot)
        a3 = (x_shift + (2.0 - xs_bot), 2.0 - ys_a)
        a4 = (x_shift + (2.0 - ys_a), 2.0 - xs_bot)
        diag = (np.array([x_shift + s, x_shift + 2.0 - s]), np.array([s, 2.0 - s]))
        return a1, a2, a3, a4, diag

    for half_idx, x_shift in enumerate([0.0, 2.0]):
        a1, a2, a3, a4, diag = build_2x2_arcs(x_shift)
        p_bl = [(x_shift, 0)] + list(zip(a1[0], a1[1])) + list(zip(a2[0][::-1], a2[1][::-1]))
        p_tr = [(x_shift + 2, 2)] + list(zip(a3[0], a3[1])) + list(zip(a4[0][::-1], a4[1][::-1]))
        p_br = [(x_shift + 2, 0)] + list(zip(a4[0], a4[1])) + [(x_shift + s, s)] + list(zip(a1[0][::-1], a1[1][::-1]))
        p_tl = [(x_shift, 2)] + list(zip(a2[0], a2[1])) + [(x_shift + 2 - s, 2 - s)] + list(zip(a3[0][::-1], a3[1][::-1]))
        cols = PIECE_COLORS_8[half_idx * 4 : (half_idx + 1) * 4]
        for poly, col in zip([p_bl, p_tr, p_br, p_tl], cols):
            ax2.add_patch(Polygon(poly, facecolor=col, edgecolor="none"))
        for curve in (a1, a2, a3, a4, diag):
            ax2.plot(curve[0], curve[1], color=CURVED_COLOR, linewidth=2.6)
        ax2.plot([x_shift + s, x_shift + 2.0 - s], [s, 2.0 - s], "o", color=CURVED_COLOR, markersize=5)
        for lx, ly in [(0.45, 0.45), (1.55, 1.55), (1.55, 0.45), (0.45, 1.65)]:
            ax2.text(x_shift + lx, ly, "V=1", ha="center", va="center", fontsize=8.5, color="#5C4000")

    ax2.plot([2, 2], [0, 2], color=CURVED_COLOR, linewidth=2.6)
    ax2.add_patch(Rectangle((0, 0), 4, 2, facecolor="none", edgecolor=BUTTER_EDGE, linewidth=2.5))
    ax2.annotate("120° triple\njunctions\n(15° arcs)", xy=(s, s), xytext=(0.12, 1.10),
                 fontsize=8.0, color=CURVED_COLOR, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=CURVED_COLOR, lw=1.1))
    ax2.set_title(f"Curved Plateau Twin Double-Y (Beats AM–GM Cubes!)\nS = {S_curved:.4f} < 10.0000 (−{(1-S_curved/10)*100:.2f}%)",
                  fontsize=10.8, fontweight="bold", color=CURVED_COLOR)

    for ax in (ax1, ax2):
        ax.set_xlim(-0.15, 4.15)
        ax.set_ylim(-0.15, 2.15)
        ax.set_aspect("equal")
        ax.set_xlabel("x", fontsize=9)
        ax.set_ylabel("y", fontsize=9)
        ax.grid(True, linestyle=":", alpha=0.35)

    ax3 = fig.add_subplot(2, 2, 3, projection="3d")
    draw_3d_box_wireframe(ax3, 4, 2, 1)
    for x in [1.0, 2.0, 3.0]:
        add_vertical_ribbon_3d(ax3, np.array([x, x]), np.array([0.0, 2.0]), 1.0, LINEAR_COLOR, 0.45)
    add_vertical_ribbon_3d(ax3, np.array([0.0, 4.0]), np.array([1.0, 1.0]), 1.0, LINEAR_COLOR, 0.42)
    style_3d_butter_ax(ax3, title="3D View: 4×2×1 Unit-Cube Grid (S = 10.000)")

    ax4 = fig.add_subplot(2, 2, 4, projection="3d")
    draw_3d_box_wireframe(ax4, 4, 2, 1)
    add_vertical_ribbon_3d(ax4, np.array([2.0, 2.0]), np.array([0.0, 2.0]), 1.0, CURVED_COLOR, 0.45)
    for x_shift in [0.0, 2.0]:
        a1, a2, a3, a4, diag = build_2x2_arcs(x_shift)
        for curve in (a1, a2, a3, a4):
            add_vertical_ribbon_3d(ax4, curve[0][::5], curve[1][::5], 1.0, CURVED_COLOR, 0.48)
        add_vertical_ribbon_3d(ax4, diag[0], diag[1], 1.0, CURVED_COLOR, 0.55)
    style_3d_butter_ax(ax4, title=f"3D View: Curved Plateau Twin Double-Y (S = {S_curved:.3f})")

    fig.suptitle("1 × 2 × 4 Butter Block Divided into n = 8 Equal Pieces (v = 1 each)",
                 fontsize=13.5, fontweight="bold", y=0.98)
    plt.tight_layout(rect=[0, 0, 1, 0.94])
    plt.savefig(out_path, dpi=200, bbox_inches="tight")
    plt.close(fig)


def plot_3d_and_scaling(out_path):
    """Figure 3: n=2 global optimum, 3D corner eighth-sphere vs cube, and large-n scaling curves."""
    fig = plt.figure(figsize=(15.5, 5.2), dpi=200)
    fig.patch.set_facecolor("white")

    ax1 = fig.add_subplot(1, 3, 1, projection="3d")
    draw_3d_box_wireframe(ax1, 4, 2, 1)
    add_vertical_ribbon_3d(ax1, np.array([2.0, 2.0]), np.array([0.0, 2.0]), 1.0, LINEAR_COLOR, 0.60)
    style_3d_butter_ax(ax1, title="n = 2 Global Optimum\nFlat Cut S = bc = 2 (Linear = Curved)")

    ax2 = fig.add_subplot(1, 3, 2, projection="3d")
    draw_3d_box_wireframe(ax2, 1.2, 1.2, 1.0, alpha=0.10)
    v = 0.25
    sc = v ** (1.0 / 3.0)
    cube_edges = [
        ([sc, sc], [0, sc], [0, 0]), ([0, sc], [sc, sc], [0, 0]),
        ([sc, sc], [0, sc], [sc, sc]), ([0, sc], [sc, sc], [sc, sc]),
        ([sc, sc], [0, 0], [0, sc]), ([sc, sc], [sc, sc], [0, sc]),
        ([0, 0], [sc, sc], [0, sc]),
        ([0, sc], [0, 0], [sc, sc]), ([0, 0], [0, sc], [sc, sc]),
    ]
    for xs, ys, zs in cube_edges:
        ax2.plot(xs, ys, zs, color=LINEAR_COLOR, linestyle="--", linewidth=1.8)
    r = (6.0 * v / math.pi) ** (1.0 / 3.0)
    u = np.linspace(0, math.pi / 2, 30)
    w = np.linspace(0, math.pi / 2, 30)
    U, W = np.meshgrid(u, w)
    X = r * np.sin(U) * np.cos(W)
    Y = r * np.sin(U) * np.sin(W)
    Z = r * np.cos(U)
    ax2.plot_surface(X, Y, Z, color=CURVED_COLOR, alpha=0.60, edgecolor="#880E4F", linewidth=0.25)
    ax2.set_xlim(0, 1.2)
    ax2.set_ylim(0, 1.2)
    ax2.set_zlim(0, 1.0)
    ax2.set_box_aspect((1.2, 1.2, 1.0))
    ax2.view_init(elev=25, azim=38)
    ax2.set_xlabel("x", fontsize=8.5)
    ax2.set_ylabel("y", fontsize=8.5)
    ax2.set_zlabel("z", fontsize=8.5)
    ax2.set_title("3D Corner Piece (v = 1/4)\nCube (dashed): 3.000·v^(2/3)\nEighth-Sphere (red): 2.418·v^(2/3) (−19.4%)",
                  fontsize=9.5, fontweight="bold")

    ax3 = fig.add_subplot(1, 3, 3)
    ns = np.linspace(8, 200, 300)
    V23 = 8.0 ** (2.0 / 3.0)
    outer_half = 14.0
    c_iso = (9.0 * math.pi / 2.0) ** (1.0 / 3.0)

    S_grid = 3.000 * V23 * ns ** (1.0 / 3.0) - outer_half
    S_trunc = 2.6574 * V23 * ns ** (1.0 / 3.0) - outer_half
    S_kelvin = 2.653 * V23 * ns ** (1.0 / 3.0) - outer_half
    S_wp = 2.644 * V23 * ns ** (1.0 / 3.0) - outer_half
    S_iso = c_iso * V23 * ns ** (1.0 / 3.0) - outer_half

    ax3.plot(ns, S_grid, color=LINEAR_COLOR, linewidth=2.4, label="Cubic Grid (Linear): 3.000")
    ax3.plot(ns, S_trunc, color="#6A1B9A", linewidth=1.8, linestyle="-.", label="Trunc. Octahedra (Planar): 2.657")
    ax3.plot(ns, S_kelvin, color="#EF6C00", linewidth=2.0, linestyle="--", label="Kelvin Foam (Curved): 2.653")
    ax3.plot(ns, S_wp, color=CURVED_COLOR, linewidth=2.4, label="Weaire–Phelan (Curved): 2.644")
    ax3.plot(ns, S_iso, color="#37474F", linewidth=1.8, linestyle=":", label="3D Isoperimetric LB: 2.418")
    ax3.scatter([8, 64], [10, 34], color=LINEAR_COLOR, zorder=5, s=38)
    ax3.annotate("(8, 10)", xy=(8, 10), xytext=(18, 7), fontsize=8.5, color=LINEAR_COLOR, fontweight="bold")
    ax3.annotate("(64, 34)", xy=(64, 34), xytext=(44, 38), fontsize=8.5, color=LINEAR_COLOR, fontweight="bold")

    ax3.set_title("Asymptotic Cut Area S(n) on 1 × 2 × 4 Butter\nCurved Foam Saves ~11.9% vs. Cubic Grid", fontsize=9.8, fontweight="bold")
    ax3.set_xlabel("Number of Equal Pieces n", fontsize=9)
    ax3.set_ylabel("Total Internal Cut Area S", fontsize=9)
    ax3.legend(fontsize=7.8, loc="upper left", frameon=True)
    ax3.grid(True, linestyle=":", alpha=0.45)

    plt.tight_layout()
    plt.savefig(out_path, dpi=200, bbox_inches="tight")
    plt.close(fig)


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "Figures")
    os.makedirs(out_dir, exist_ok=True)
    verify_all_formulas()
    plot_n4_comparison(os.path.join(out_dir, "butter_1x2x4_n4_comparison.png"))
    plot_n8_comparison(os.path.join(out_dir, "butter_1x2x4_n8_comparison.png"))
    plot_3d_and_scaling(os.path.join(out_dir, "butter_1x2x4_3d_and_scaling.png"))
    print(f"Saved 3 figures to {os.path.abspath(out_dir)}")


if __name__ == "__main__":
    main()
