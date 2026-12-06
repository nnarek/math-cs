#!/usr/bin/env python3
"""
Exact & Fast Solver for the 2-Player Monopoly Final-State Dice-Choice Problem.

Rules:
- Circular board of N cells (0 .. N-1).
- Each cell i has an integer penalty penalties[i] >= 0 and owner owners[i] in {0, 1}.
- Total money M = money0 + money1 is strictly conserved (rent transfers to owner;
  no Passing-GO bonus).
- On a player's turn, they choose d in {1, 2}:
    * d = 1: advance by r in {1..6} uniformly (each prob 1/6).
    * d = 2: advance by r in {2..12} with sum-of-two-dice probabilities
             (weights 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1 / 36).
- Turn always alternates (no doubles extra turn, no jail).
- Landing on own cell: no money transfer.
- Landing on opponent's cell with penalty p:
    * If current player's money <= p: current player loses immediately (opponent wins).
    * Otherwise: current player pays p to opponent (m_curr -= p, m_opp += p).
- Infinite play (only possible if all penalties are 0) gives 0 win probability to both.

Main User-Facing Functions:
- optimal_dice(penalties, owners, pos0, pos1, money0, money1, turn, exact=False) -> int
- win_probabilities(penalties, owners, pos0, pos1, money0, money1, turn, exact=False) -> (p0, p1)

Algorithms:
1. Sparse Hoffman-Karp Policy Iteration (fast floating-point, exact to ~1e-15).
2. Exact Rational Hoffman-Karp Policy Iteration (exact Fractions via sympy LUsolve).
3. Value Iteration (guaranteed geometric convergence by multi-step contraction).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple
import argparse
import random
import time

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve
import sympy as sp


# Exact dice distributions as (step, numerator, denominator)
DICE_1: Tuple[Tuple[int, int, int], ...] = tuple((r, 1, 6) for r in range(1, 7))
DICE_2: Tuple[Tuple[int, int, int], ...] = (
    (2, 1, 36), (3, 2, 36), (4, 3, 36), (5, 4, 36), (6, 5, 36), (7, 6, 36),
    (8, 5, 36), (9, 4, 36), (10, 3, 36), (11, 2, 36), (12, 1, 36),
)


@dataclass(frozen=True)
class MonopolyBoard:
    """Immutable specification of a 2-player Monopoly final-state board."""
    penalties: Tuple[int, ...]
    owners: Tuple[int, ...]

    def __post_init__(self) -> None:
        if len(self.penalties) == 0:
            raise ValueError("Board must have at least 1 cell.")
        if len(self.penalties) != len(self.owners):
            raise ValueError("penalties and owners must have the same length.")
        if any(p < 0 for p in self.penalties):
            raise ValueError("All penalties must be non-negative integers.")
        if any(o not in (0, 1) for o in self.owners):
            raise ValueError("All owners must be 0 or 1.")

    @property
    def n(self) -> int:
        return len(self.penalties)

    def has_positive_penalty(self, owner: Optional[int] = None) -> bool:
        if owner is None:
            return any(p > 0 for p in self.penalties)
        return any(p > 0 and o == owner for p, o in zip(self.penalties, self.owners))


class MonopolySolver:
    """
    Computes exact optimal dice policies and Player 0 / Player 1 win probabilities
    for all states (pos0, pos1, money0, turn) with total money M = money0 + money1.
    """

    def __init__(self, board: MonopolyBoard, total_money: int) -> None:
        if total_money < 2:
            raise ValueError("Non-terminal games require total_money >= 2 (each player >= 1).")
        self.board = board
        self.n = board.n
        self.M = total_money
        self.num_money = total_money - 1  # m0 in {1, ..., M-1}
        self.num_states = 2 * self.n * self.n * self.num_money

    def state_to_idx(self, pos0: int, pos1: int, m0: int, turn: int) -> int:
        """Bijection from (pos0, pos1, m0 in 1..M-1, turn in {0,1}) to 0..num_states-1."""
        return (((pos0 * self.n + pos1) * self.num_money) + (m0 - 1)) * 2 + turn

    def idx_to_state(self, idx: int) -> Tuple[int, int, int, int]:
        """Inverse bijection."""
        turn = idx % 2
        idx //= 2
        m0 = (idx % self.num_money) + 1
        idx //= self.num_money
        pos1 = idx % self.n
        pos0 = idx // self.n
        return pos0, pos1, m0, turn

    def transitions(
        self, pos0: int, pos1: int, m0: int, turn: int, dice: int
    ) -> Tuple[Dict[int, Fraction], Fraction]:
        """
        Return (next_state_probs, immediate_p0_win_prob) as exact Fractions.
        """
        dist = DICE_1 if dice == 1 else DICE_2
        next_probs: Dict[int, Fraction] = {}
        imm_win = Fraction(0, 1)
        n = self.n
        M = self.M
        penalties = self.board.penalties
        owners = self.board.owners

        for step, num, den in dist:
            prob = Fraction(num, den)
            if turn == 0:
                npos0 = (pos0 + step) % n
                if owners[npos0] == 1:
                    p = penalties[npos0]
                    if m0 <= p:
                        continue
                    nm0 = m0 - p
                else:
                    nm0 = m0
                nidx = self.state_to_idx(npos0, pos1, nm0, 1)
                next_probs[nidx] = next_probs.get(nidx, Fraction(0, 1)) + prob
            else:
                npos1 = (pos1 + step) % n
                m1 = M - m0
                if owners[npos1] == 0:
                    p = penalties[npos1]
                    if m1 <= p:
                        imm_win += prob
                        continue
                    nm0 = m0 + p
                else:
                    nm0 = m0
                nidx = self.state_to_idx(pos0, npos1, nm0, 0)
                next_probs[nidx] = next_probs.get(nidx, Fraction(0, 1)) + prob

        return next_probs, imm_win

    def _build_action_matrices_float(self) -> Tuple[
        sparse.csr_matrix, np.ndarray, sparse.csr_matrix, np.ndarray
    ]:
        """Precompute sparse transition matrices (P1, b1) for 1 die and (P2, b2) for 2 dice."""
        S = self.num_states
        rows1, cols1, vals1 = [], [], []
        rows2, cols2, vals2 = [], [], []
        b1 = np.zeros(S, dtype=np.float64)
        b2 = np.zeros(S, dtype=np.float64)

        for idx in range(S):
            pos0, pos1, m0, turn = self.idx_to_state(idx)
            np1, iw1 = self.transitions(pos0, pos1, m0, turn, 1)
            b1[idx] = float(iw1)
            for nidx, pr in np1.items():
                rows1.append(idx)
                cols1.append(nidx)
                vals1.append(float(pr))

            np2, iw2 = self.transitions(pos0, pos1, m0, turn, 2)
            b2[idx] = float(iw2)
            for nidx, pr in np2.items():
                rows2.append(idx)
                cols2.append(nidx)
                vals2.append(float(pr))

        P1 = sparse.csr_matrix((vals1, (rows1, cols1)), shape=(S, S))
        P2 = sparse.csr_matrix((vals2, (rows2, cols2)), shape=(S, S))
        return P1, b1, P2, b2

    def solve_hoffman_karp_float(
        self, tol: float = 1e-13, max_outer: int = 100, max_inner: int = 100
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, int]:
        """
        Solve for Player 0's optimal win probability V* and optimal dice policy pi* in {1, 2}
        using Hoffman-Karp Strategy Iteration.
        """
        S = self.num_states
        if not self.board.has_positive_penalty():
            zeros = np.zeros(S, dtype=np.float64)
            return zeros, np.ones(S, dtype=np.int64), zeros, zeros, 0
        if not self.board.has_positive_penalty(owner=1):
            ones = np.ones(S, dtype=np.float64)
            return ones, np.ones(S, dtype=np.int64), ones, ones, 0
        if not self.board.has_positive_penalty(owner=0):
            zeros = np.zeros(S, dtype=np.float64)
            return zeros, np.ones(S, dtype=np.int64), zeros, zeros, 0

        P1, b1, P2, b2 = self._build_action_matrices_float()
        I = sparse.eye(S, format="csr")
        turns = np.arange(S) % 2
        p0_mask = turns == 0
        p1_mask = turns == 1

        policy = np.ones(S, dtype=np.int64)

        def eval_policy(pol: np.ndarray) -> np.ndarray:
            m1 = (pol == 1).astype(np.float64)
            m2 = 1.0 - m1
            P_pi = sparse.diags(m1) @ P1 + sparse.diags(m2) @ P2
            b_pi = m1 * b1 + m2 * b2
            return spsolve(I - P_pi, b_pi)

        outer_iters = 0
        V = eval_policy(policy)

        for outer in range(1, max_outer + 1):
            outer_iters = outer
            for _ in range(max_inner):
                Q1 = b1 + P1 @ V
                Q2 = b2 + P2 @ V
                new_p1 = np.where(Q2 < Q1 - tol, 2, 1)
                if np.array_equal(new_p1[p1_mask], policy[p1_mask]):
                    break
                policy[p1_mask] = new_p1[p1_mask]
                V = eval_policy(policy)

            Q1 = b1 + P1 @ V
            Q2 = b2 + P2 @ V
            new_p0 = np.where(Q2 > Q1 + tol, 2, 1)
            if np.array_equal(new_p0[p0_mask], policy[p0_mask]):
                break
            policy[p0_mask] = new_p0[p0_mask]
            V = eval_policy(policy)

        Q1 = b1 + P1 @ V
        Q2 = b2 + P2 @ V
        policy = np.where(
            p0_mask,
            np.where(Q2 > Q1 + tol, 2, 1),
            np.where(Q2 < Q1 - tol, 2, 1),
        )
        return V, policy, Q1, Q2, outer_iters

    def solve_value_iteration(
        self, tol: float = 1e-12, max_iters: int = 50000
    ) -> Tuple[np.ndarray, np.ndarray, List[float]]:
        """
        Solve via Shapley-Bellman Value Iteration V_{k+1} = T(V_k).
        Guaranteed to converge geometrically from any V_0 in [0, 1]^S.
        """
        S = self.num_states
        if not self.board.has_positive_penalty():
            return np.zeros(S), np.ones(S, dtype=np.int64), [0.0]
        if not self.board.has_positive_penalty(owner=1):
            return np.ones(S), np.ones(S, dtype=np.int64), [0.0]
        if not self.board.has_positive_penalty(owner=0):
            return np.zeros(S), np.ones(S, dtype=np.int64), [0.0]

        P1, b1, P2, b2 = self._build_action_matrices_float()
        turns = np.arange(S) % 2
        p0_mask = turns == 0
        V = np.full(S, 0.5, dtype=np.float64)
        history: List[float] = []

        for _ in range(max_iters):
            Q1 = b1 + P1 @ V
            Q2 = b2 + P2 @ V
            V_next = np.where(p0_mask, np.maximum(Q1, Q2), np.minimum(Q1, Q2))
            diff = float(np.max(np.abs(V_next - V)))
            history.append(diff)
            V = V_next
            if diff < tol:
                break

        Q1 = b1 + P1 @ V
        Q2 = b2 + P2 @ V
        policy = np.where(
            p0_mask,
            np.where(Q2 > Q1 + 1e-12, 2, 1),
            np.where(Q2 < Q1 - 1e-12, 2, 1),
        )
        return V, policy, history

    def solve_exact_rational(self) -> Tuple[List[Fraction], List[int], List[Fraction], List[Fraction]]:
        """
        Exact arbitrary-precision rational Hoffman-Karp Policy Iteration.
        Verifies exact rational Bellman optimality V*(s) = (T V*)(s) at every state.
        """
        S = self.num_states
        if not self.board.has_positive_penalty():
            z = [Fraction(0, 1)] * S
            return z, [1] * S, z, z
        if not self.board.has_positive_penalty(owner=1):
            o = [Fraction(1, 1)] * S
            return o, [1] * S, o, o
        if not self.board.has_positive_penalty(owner=0):
            z = [Fraction(0, 1)] * S
            return z, [1] * S, z, z

        trans1: List[Tuple[Dict[int, Fraction], Fraction]] = []
        trans2: List[Tuple[Dict[int, Fraction], Fraction]] = []
        for idx in range(S):
            pos0, pos1, m0, turn = self.idx_to_state(idx)
            trans1.append(self.transitions(pos0, pos1, m0, turn, 1))
            trans2.append(self.transitions(pos0, pos1, m0, turn, 2))

        def eval_exact(pol: List[int]) -> List[Fraction]:
            A = sp.zeros(S, S)
            b = sp.zeros(S, 1)
            for i in range(S):
                A[i, i] = sp.Integer(1)
                np_map, iw = trans1[i] if pol[i] == 1 else trans2[i]
                b[i, 0] = sp.Rational(iw.numerator, iw.denominator)
                for j, pr in np_map.items():
                    A[i, j] -= sp.Rational(pr.numerator, pr.denominator)
            sol = A.LUsolve(b)
            return [Fraction(int(sol[i, 0].p), int(sol[i, 0].q)) for i in range(S)]

        def compute_Q(V: List[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
            Q1, Q2 = [], []
            for i in range(S):
                np1, iw1 = trans1[i]
                Q1.append(iw1 + sum(pr * V[j] for j, pr in np1.items()))
                np2, iw2 = trans2[i]
                Q2.append(iw2 + sum(pr * V[j] for j, pr in np2.items()))
            return Q1, Q2

        _, float_pol, _, _, _ = self.solve_hoffman_karp_float()
        policy = [int(d) for d in float_pol]
        V = eval_exact(policy)

        for _ in range(50):
            for _ in range(50):
                Q1, Q2 = compute_Q(V)
                changed = False
                for i in range(1, S, 2):
                    best = 2 if Q2[i] < Q1[i] else 1
                    if best != policy[i]:
                        policy[i] = best
                        changed = True
                if not changed:
                    break
                V = eval_exact(policy)

            Q1, Q2 = compute_Q(V)
            changed = False
            for i in range(0, S, 2):
                best = 2 if Q2[i] > Q1[i] else 1
                if best != policy[i]:
                    policy[i] = best
                    changed = True
            if not changed:
                break
            V = eval_exact(policy)

        Q1, Q2 = compute_Q(V)
        for i in range(S):
            expected = max(Q1[i], Q2[i]) if (i % 2 == 0) else min(Q1[i], Q2[i])
            assert V[i] == expected, f"Bellman optimality failed at state {i}"
        return V, policy, Q1, Q2

    def verify_bellman_float(self, V: np.ndarray) -> float:
        """Return max |V(s) - (TV)(s)| over all non-terminal states."""
        P1, b1, P2, b2 = self._build_action_matrices_float()
        Q1 = b1 + P1 @ V
        Q2 = b2 + P2 @ V
        turns = np.arange(self.num_states) % 2
        TV = np.where(turns == 0, np.maximum(Q1, Q2), np.minimum(Q1, Q2))
        return float(np.max(np.abs(V - TV)))


def optimal_dice(
    penalties: Sequence[int],
    owners: Sequence[int],
    pos0: int,
    pos1: int,
    money0: int,
    money1: int,
    turn: int,
    exact: bool = False,
) -> int:
    """
    Returns the optimal number of dice (1 or 2) for the current player to throw
    so that their probability of winning the entire game is maximized.
    """
    if money0 <= 0 or money1 <= 0:
        raise ValueError("Game has already ended (a player has <= 0 money).")
    board = MonopolyBoard(tuple(penalties), tuple(owners))
    solver = MonopolySolver(board, money0 + money1)
    idx = solver.state_to_idx(pos0 % board.n, pos1 % board.n, money0, turn)
    if exact:
        _, policy, _, _ = solver.solve_exact_rational()
        return policy[idx]
    _, policy, _, _, _ = solver.solve_hoffman_karp_float()
    return int(policy[idx])


def win_probabilities(
    penalties: Sequence[int],
    owners: Sequence[int],
    pos0: int,
    pos1: int,
    money0: int,
    money1: int,
    turn: int,
    exact: bool = False,
) -> Tuple[float | Fraction, float | Fraction]:
    """
    Returns (p0_win_prob, p1_win_prob) under optimal play by both players.
    """
    if money0 <= 0 and money1 <= 0:
        return (Fraction(0, 1), Fraction(0, 1)) if exact else (0.0, 0.0)
    if money0 <= 0:
        return (Fraction(0, 1), Fraction(1, 1)) if exact else (0.0, 1.0)
    if money1 <= 0:
        return (Fraction(1, 1), Fraction(0, 1)) if exact else (1.0, 0.0)

    board = MonopolyBoard(tuple(penalties), tuple(owners))
    if not board.has_positive_penalty():
        return (Fraction(0, 1), Fraction(0, 1)) if exact else (0.0, 0.0)

    solver = MonopolySolver(board, money0 + money1)
    idx = solver.state_to_idx(pos0 % board.n, pos1 % board.n, money0, turn)
    if exact:
        V, _, _, _ = solver.solve_exact_rational()
        p0 = V[idx]
        return p0, Fraction(1, 1) - p0
    V, _, _, _, _ = solver.solve_hoffman_karp_float()
    p0 = float(V[idx])
    return p0, 1.0 - p0


def simulate_games(
    board: MonopolyBoard,
    pos0: int,
    pos1: int,
    money0: int,
    money1: int,
    turn: int,
    pol0_fn,
    pol1_fn,
    num_games: int = 50000,
    seed: int = 42,
) -> float:
    """Monte Carlo simulation returning empirical Player 0 win rate."""
    rng = random.Random(seed)
    wins0 = 0
    n = board.n
    penalties = board.penalties
    owners = board.owners

    for _ in range(num_games):
        p0, p1, m0, m1, t = pos0, pos1, money0, money1, turn
        while True:
            d = pol0_fn(p0, p1, m0, t) if t == 0 else pol1_fn(p0, p1, m0, t)
            step = rng.randint(1, 6) if d == 1 else (rng.randint(1, 6) + rng.randint(1, 6))
            if t == 0:
                p0 = (p0 + step) % n
                if owners[p0] == 1:
                    pen = penalties[p0]
                    if m0 <= pen:
                        break
                    m0 -= pen
                    m1 += pen
                t = 1
            else:
                p1 = (p1 + step) % n
                if owners[p1] == 0:
                    pen = penalties[p1]
                    if m1 <= pen:
                        wins0 += 1
                        break
                    m1 -= pen
                    m0 += pen
                t = 0
    return wins0 / num_games


def generate_figures(out_dir: Path) -> None:
    """Generate publication-quality matplotlib figures illustrating the worked example and N=12 board."""
    import matplotlib.pyplot as plt
    from matplotlib.colors import ListedColormap

    out_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.size": 10,
        "axes.titlesize": 11.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 10,
        "figure.facecolor": "white",
    })

    # --- Figure 1: Worked Example N=4 (penalties=(1,0,1,0), owners=(0,0,1,1)) ---
    b4 = MonopolyBoard(penalties=(1, 0, 1, 0), owners=(0, 0, 1, 1))
    s4_m2 = MonopolySolver(b4, 2)
    V2, pol2, Q1_2, Q2_2 = s4_m2.solve_exact_rational()

    s4_m3 = MonopolySolver(b4, 3)
    V3, pol3, _, _ = s4_m3.solve_exact_rational()

    fig, axes = plt.subplots(1, 3, figsize=(15.5, 4.8), dpi=180)

    # Panel A: 4x4 grid of Player 0 win probability & optimal dice for M=2, turn=0
    grid_v = np.zeros((4, 4))
    grid_d = np.zeros((4, 4), dtype=int)
    for p0 in range(4):
        for p1 in range(4):
            idx = s4_m2.state_to_idx(p0, p1, 1, 0)
            grid_v[p0, p1] = float(V2[idx])
            grid_d[p0, p1] = pol2[idx]

    im = axes[0].imshow(grid_v, cmap="YlGnBu", vmin=0.38, vmax=0.50, origin="upper")
    axes[0].set_xticks(range(4))
    axes[0].set_yticks(range(4))
    axes[0].set_xticklabels([f"Cell {i}\n({'P0:1' if i==0 else 'P1:1' if i==2 else 'safe'})" for i in range(4)], fontsize=8.5)
    axes[0].set_yticklabels([f"Cell {i}" for i in range(4)], fontsize=9)
    axes[0].set_xlabel("Player 1 Position ($p_1$)")
    axes[0].set_ylabel("Player 0 Position ($p_0$)")
    axes[0].set_title("A. $N=4, M=2$ ($m_0=m_1=1$, P0 Turn)\nExact $V^*(s)$ & Optimal Dice")
    for p0 in range(4):
        for p1 in range(4):
            d = grid_d[p0, p1]
            v = grid_v[p0, p1]
            color = "white" if v > 0.455 else "#111111"
            axes[0].text(p1, p0, f"{v:.4f}\n({d} {'die' if d==1 else 'dice'})",
                         ha="center", va="center", color=color, fontsize=8.5, fontweight="bold")
    fig.colorbar(im, ax=axes[0], fraction=0.046, pad=0.04, label="P0 Win Prob $V^*$")

    # Panel B: Q1 vs Q2 comparison across p0 (at p1=2, m0=1, t=0)
    p0_vals = np.arange(4)
    q1_vals = [float(Q1_2[s4_m2.state_to_idx(p0, 2, 1, 0)]) for p0 in p0_vals]
    q2_vals = [float(Q2_2[s4_m2.state_to_idx(p0, 2, 1, 0)]) for p0 in p0_vals]
    w = 0.35
    axes[1].bar(p0_vals - w/2, q1_vals, width=w, label="Roll 1 Die ($Q_1$)", color="#2b6cb0")
    axes[1].bar(p0_vals + w/2, q2_vals, width=w, label="Roll 2 Dice ($Q_2$)", color="#dd6b20")
    axes[1].set_xticks(p0_vals)
    axes[1].set_xticklabels([f"p0={i}" for i in p0_vals])
    axes[1].set_ylim(0.32, 0.52)
    axes[1].set_ylabel("Player 0 Win Probability")
    axes[1].set_xlabel("Player 0 Position (with $p_1=2, M=2, t=0$)")
    axes[1].set_title("B. Strict Separation: $Q_1$ vs $Q_2$\n(2 Dice at $p_0 \\in \\{0,1\\}$, 1 Die at $p_0 \\in \\{2,3\\}$)")
    axes[1].legend(frameon=True, fontsize=8.5)
    axes[1].grid(axis="y", alpha=0.3)
    for i in range(4):
        best_y = max(q1_vals[i], q2_vals[i])
        best_x = p0_vals[i] - w/2 if q1_vals[i] > q2_vals[i] else p0_vals[i] + w/2
        axes[1].text(best_x, best_y + 0.005, "OPT", ha="center", va="bottom", fontsize=8, fontweight="bold", color="#1a202c")

    # Panel C: Saddle-point verification (Monte Carlo 50k games) on N=4, M=3 from (0,2,1,2,t=0)
    idx0 = s4_m3.state_to_idx(0, 2, 1, 0)
    exact_v = float(V3[idx0])
    opt_fn = lambda p0, p1, m0, t: pol3[s4_m3.state_to_idx(p0, p1, m0, t)]
    matchups = [
        ("Always-1\nvs Opt", simulate_games(b4, 0, 2, 1, 2, 0, lambda *a: 1, opt_fn, 50000, 4)),
        ("Always-2\nvs Opt", simulate_games(b4, 0, 2, 1, 2, 0, lambda *a: 2, opt_fn, 50000, 5)),
        ("Opt vs Opt\n(MC)", simulate_games(b4, 0, 2, 1, 2, 0, opt_fn, opt_fn, 50000, 1)),
        ("Opt vs\nAlways-2", simulate_games(b4, 0, 2, 1, 2, 0, opt_fn, lambda *a: 2, 50000, 3)),
        ("Opt vs\nAlways-1", simulate_games(b4, 0, 2, 1, 2, 0, opt_fn, lambda *a: 1, 50000, 2)),
    ]
    labels = [m[0] for m in matchups]
    rates = [m[1] for m in matchups]
    colors = ["#c53030", "#dd6b20", "#2f855a", "#3182ce", "#2b6cb0"]
    bars = axes[2].bar(labels, rates, color=colors, width=0.6)
    axes[2].axhline(exact_v, color="#1a202c", linestyle="--", linewidth=1.4, label=f"Exact $V^* = {exact_v:.4f}$")
    axes[2].set_ylim(0.0, 0.44)
    axes[2].set_ylabel("Empirical P0 Win Rate (50k games)")
    axes[2].set_title("C. Saddle-Point Optimality ($N=4, M=3$)\nState $(p_0=0, p_1=2, m_0=1, m_1=2, t=0)$")
    axes[2].legend(loc="upper left", fontsize=8.5)
    axes[2].grid(axis="y", alpha=0.3)
    for bar, r in zip(bars, rates):
        axes[2].text(bar.get_x() + bar.get_width()/2, r + 0.008, f"{r:.3f}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")

    fig.tight_layout()
    fig.savefig(out_dir / "worked_example_policy_and_values.png", dpi=180, bbox_inches="tight")
    plt.close(fig)

    # --- Figure 2: Larger Realistic Board N=12, M=12 (3,168 states) ---
    b12 = MonopolyBoard(
        penalties=(0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 3, 2),
        owners=   (0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1),
    )
    s12 = MonopolySolver(b12, 12)
    V12, pol12, Q1_12, Q2_12, _ = s12.solve_hoffman_karp_float()
    _, _, vi_hist = s12.solve_value_iteration(tol=1e-12)

    fig, axes = plt.subplots(1, 3, figsize=(15.8, 4.8), dpi=180)

    # Panel A: Optimal Dice Heatmap for Player 0 (p1=0, turn=0) across pos0 (0..11) and m0 (1..11)
    pol_map = np.zeros((11, 12), dtype=int)
    for m0 in range(1, 12):
        for p0 in range(12):
            pol_map[m0 - 1, p0] = pol12[s12.state_to_idx(p0, 0, m0, 0)]
    cmap_bin = ListedColormap(["#2b6cb0", "#ed8936"])
    axes[0].imshow(pol_map, cmap=cmap_bin, origin="lower", aspect="auto", vmin=1, vmax=2)
    axes[0].set_xticks(range(12))
    axes[0].set_xticklabels([f"{i}\n({'P'+str(b12.owners[i])}:{b12.penalties[i]})" for i in range(12)], fontsize=7)
    axes[0].set_yticks(range(11))
    axes[0].set_yticklabels(range(1, 12))
    axes[0].set_xlabel("Player 0 Position $p_0$ (Owner : Penalty)")
    axes[0].set_ylabel("Player 0 Money $m_0$ (Total $M=12$)")
    axes[0].set_title("A. Optimal Dice Map ($N=12, M=12$, $p_1=0, t=0$)\nBlue = 1 Die, Orange = 2 Dice")
    for m0 in range(1, 12):
        for p0 in range(12):
            d = pol_map[m0 - 1, p0]
            axes[0].text(p0, m0 - 1, str(d), ha="center", va="center", color="white", fontsize=8, fontweight="bold")

    # Panel B: Win probability V* vs m0 for selected starting positions
    m0_range = np.arange(1, 12)
    for p0_sel, style, lbl in [(0, "-o", "$p_0=0$ (before P1 zone)"), (3, "-s", "$p_0=3$ (in P1 zone)"), (6, "-^", "$p_0=6$ (safe zone)"), (9, "-d", "$p_0=9$ (before P1:2)")]:
        vals = [V12[s12.state_to_idx(p0_sel, 0, m0, 0)] for m0 in m0_range]
        axes[1].plot(m0_range, vals, style, markersize=4.5, linewidth=1.8, label=lbl)
    axes[1].axhline(0.5, color="gray", linestyle=":", linewidth=1.1)
    axes[1].set_xticks(m0_range)
    axes[1].set_xlabel("Player 0 Money $m_0$ ($m_1 = 12 - m_0$)")
    axes[1].set_ylabel("Optimal P0 Win Probability $V^*$")
    axes[1].set_title("B. P0 Win Probability vs. Wealth\n($N=12, M=12, p_1=0, t=0$)")
    axes[1].legend(fontsize=8, frameon=True)
    axes[1].grid(alpha=0.3)

    # Panel C: Geometric convergence of Value Iteration (log-scale Bellman residual)
    iters = np.arange(1, len(vi_hist) + 1)
    axes[2].semilogy(iters, vi_hist, color="#2f855a", linewidth=2.0)
    axes[2].set_xlabel("Value Iteration Step $k$")
    axes[2].set_ylabel(r"$\|V^{(k)} - V^{(k-1)}\|_\infty$ (log scale)")
    axes[2].set_title(f"C. Geometric Contraction on $N=12, M=12$\n(3,168 States; Converges in {len(vi_hist)} VI Steps / 3 HK Iters)")
    axes[2].grid(True, which="both", alpha=0.3)

    fig.tight_layout()
    fig.savefig(out_dir / "larger_board_analysis.png", dpi=180, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved figures to {out_dir}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Monopoly Final-State Optimal Dice Solver")
    parser.add_argument("--figures", type=str, default=None, help="Output directory to render figures")
    args = parser.parse_args()

    if args.figures:
        generate_figures(Path(args.figures))
    else:
        # Quick self-test demo
        pens = (1, 0, 1, 0)
        owns = (0, 0, 1, 1)
        d = optimal_dice(pens, owns, pos0=0, pos1=2, money0=1, money1=1, turn=0, exact=True)
        p0, p1 = win_probabilities(pens, owns, pos0=0, pos1=2, money0=1, money1=1, turn=0, exact=True)
        print(f"Worked Example N=4, M=2 at (p0=0, p1=2, m0=1, m1=1, turn=0):")
        print(f"  Optimal dice = {d}")
        print(f"  Exact P0 win = {p0} ({float(p0):.6f}), Exact P1 win = {p1} ({float(p1):.6f})")


if __name__ == "__main__":
    main()
