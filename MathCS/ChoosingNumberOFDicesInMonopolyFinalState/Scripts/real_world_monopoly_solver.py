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
Both automatically apply exact GCD scaling to penalties and balances to minimize state space.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple
import argparse
import math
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

# Real-world 28-cell Monopoly endgame benchmark (realistic $100-multiple hotel/house rents)
REAL_WORLD_28_CELLS: Tuple[Tuple[str, int], ...] = (
    ("GO", 0), ("Mediterranean", 200), ("Baltic", 400), ("Reading RR", 200),
    ("Oriental", 500), ("Vermont", 500), ("Connecticut", 600), ("Just Visiting", 0),
    ("St. Charles", 700), ("States", 700), ("Virginia", 900), ("Penn RR", 200),
    ("St. James", 900), ("Tennessee", 900), ("New York", 1000), ("Free Parking", 0),
    ("Kentucky", 1000), ("Indiana", 1000), ("Illinois", 1100), ("B&O RR", 200),
    ("Atlantic", 1100), ("Ventnor", 1100), ("Marvin Gardens", 1200), ("Safe Corner", 0),
    ("Pacific", 1200), ("North Carolina", 1200), ("Park Place", 1500), ("Boardwalk", 2000),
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


def _gcd_scale(
    penalties: Sequence[int], money0: int, money1: int
) -> Tuple[Tuple[int, ...], int, int, int]:
    """Divide penalties and money by their exact GCD (preserves the game identically)."""
    g = math.gcd(money0, money1, *penalties)
    if g <= 1:
        return tuple(penalties), money0, money1, 1
    return tuple(p // g for p in penalties), money0 // g, money1 // g, g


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
        return (((pos0 * self.n + pos1) * self.num_money) + (m0 - 1)) * 2 + turn

    def idx_to_state(self, idx: int) -> Tuple[int, int, int, int]:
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
        self, tol: float = 1e-10, max_iters: int = 50000
    ) -> Tuple[np.ndarray, np.ndarray, List[float]]:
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
    Automatically scales penalties and balances by their GCD.
    """
    if money0 <= 0 or money1 <= 0:
        raise ValueError("Game has already ended (a player has <= 0 money).")
    spens, sm0, sm1, _ = _gcd_scale(penalties, money0, money1)
    board = MonopolyBoard(spens, tuple(owners))
    solver = MonopolySolver(board, sm0 + sm1)
    idx = solver.state_to_idx(pos0 % board.n, pos1 % board.n, sm0, turn)
    if exact:
        _, policy, _, _ = solver.solve_exact_rational()
        return policy[idx]
    if solver.num_states > 10000:
        _, policy, _ = solver.solve_value_iteration(tol=1e-9)
        return int(policy[idx])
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
    Automatically scales penalties and balances by their GCD.
    """
    if money0 <= 0 and money1 <= 0:
        return (Fraction(0, 1), Fraction(0, 1)) if exact else (0.0, 0.0)
    if money0 <= 0:
        return (Fraction(0, 1), Fraction(1, 1)) if exact else (0.0, 1.0)
    if money1 <= 0:
        return (Fraction(1, 1), Fraction(0, 1)) if exact else (1.0, 0.0)

    spens, sm0, sm1, _ = _gcd_scale(penalties, money0, money1)
    board = MonopolyBoard(spens, tuple(owners))
    if not board.has_positive_penalty():
        return (Fraction(0, 1), Fraction(0, 1)) if exact else (0.0, 0.0)

    solver = MonopolySolver(board, sm0 + sm1)
    idx = solver.state_to_idx(pos0 % board.n, pos1 % board.n, sm0, turn)
    if exact:
        V, _, _, _ = solver.solve_exact_rational()
        p0 = V[idx]
        return p0, Fraction(1, 1) - p0
    if solver.num_states > 10000:
        V, _, _ = solver.solve_value_iteration(tol=1e-9)
    else:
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
    num_games: int = 20000,
    seed: int = 42,
) -> float:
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


def solve_real_world_28cell(seed: int = 13, money0: int = 2000, money1: int = 2000) -> Dict:
    """Solve the 28-cell real-world Monopoly endgame with reproducible random ownership."""
    rng = random.Random(seed)
    owners = tuple(rng.choice([0, 1]) for _ in REAL_WORLD_28_CELLS)
    raw_penalties = tuple(r for _, r in REAL_WORLD_28_CELLS)
    spens, sm0, sm1, g = _gcd_scale(raw_penalties, money0, money1)
    board = MonopolyBoard(spens, owners)
    solver = MonopolySolver(board, sm0 + sm1)

    t0 = time.perf_counter()
    V, pol, hist = solver.solve_value_iteration(tol=1e-9, max_iters=5000)
    elapsed = time.perf_counter() - t0
    res = solver.verify_bellman_float(V)

    idx0 = solver.state_to_idx(0, 0, sm0, 0)
    opt_fn = lambda p0, p1, m0, t: int(pol[solver.state_to_idx(p0, p1, m0, t)])
    mc = {
        "Always-1 vs Opt": simulate_games(board, 0, 0, sm0, sm1, 0, lambda *a: 1, opt_fn, 20000, 101),
        "Always-2 vs Opt": simulate_games(board, 0, 0, sm0, sm1, 0, lambda *a: 2, opt_fn, 20000, 102),
        "Opt vs Opt (MC)": simulate_games(board, 0, 0, sm0, sm1, 0, opt_fn, opt_fn, 20000, 103),
        "Opt vs Always-2": simulate_games(board, 0, 0, sm0, sm1, 0, opt_fn, lambda *a: 2, 20000, 104),
        "Opt vs Always-1": simulate_games(board, 0, 0, sm0, sm1, 0, opt_fn, lambda *a: 1, 20000, 105),
    }
    return {
        "board": board, "solver": solver, "owners": owners,
        "raw_penalties": raw_penalties, "gcd": g, "sm0": sm0, "sm1": sm1,
        "V": V, "pol": pol, "hist": hist, "elapsed": elapsed, "res": res,
        "start_v": float(V[idx0]), "start_opt": int(pol[idx0]), "mc": mc,
    }


def generate_real_world_figure(out_dir: Path) -> Dict:
    """Render the 28-cell real-world Monopoly endgame visualization."""
    import matplotlib.pyplot as plt
    from matplotlib.colors import ListedColormap

    out_dir.mkdir(parents=True, exist_ok=True)
    res = solve_real_world_28cell(seed=13, money0=2000, money1=2000)
    solver: MonopolySolver = res["solver"]
    V = res["V"]
    pol = res["pol"]
    owners = res["owners"]
    raw_penalties = res["raw_penalties"]
    M_scaled = solver.M  # 40 ($100 units)

    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 11,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.5,
        "figure.facecolor": "white",
    })

    fig, axes = plt.subplots(1, 3, figsize=(17.0, 5.2), dpi=180)

    # Panel A: Optimal Dice Heatmap across all 28 cells and P0 money ($100 .. $3900)
    pol_map = np.zeros((M_scaled - 1, 28), dtype=int)
    for m0 in range(1, M_scaled):
        for p0 in range(28):
            pol_map[m0 - 1, p0] = pol[solver.state_to_idx(p0, 0, m0, 0)]

    cmap_bin = ListedColormap(["#2b6cb0", "#ed8936"])
    axes[0].imshow(pol_map, cmap=cmap_bin, origin="lower", aspect="auto", vmin=1, vmax=2)
    axes[0].set_xticks(range(0, 28, 2))
    axes[0].set_xticklabels([f"{i}\n(P{owners[i]}:${raw_penalties[i]})" for i in range(0, 28, 2)], fontsize=6.8, rotation=45, ha="right")
    yt = [4, 9, 14, 19, 24, 29, 34, 38]
    axes[0].set_yticks(yt)
    axes[0].set_yticklabels([f"${(y+1)*100}" for y in yt], fontsize=8.5)
    axes[0].set_xlabel("Player 0 Position (Cell Index, Owner : Rent)")
    axes[0].set_ylabel("Player 0 Cash $m_0$ (Total $M = \\$4,000$)")
    axes[0].set_title("A. 28-Cell Real-World Monopoly Optimal Policy\n(Blue = 1 Die, Orange = 2 Dice; $p_1=\\mathrm{GO}, t=0$)")

    # Panel B: P0 Win Probability vs Cash for 4 Corner Landmarks
    m0_dollars = np.arange(1, M_scaled) * 100
    landmarks = [
        (0, "-o", "Cell 0: GO"),
        (7, "-s", "Cell 7: Just Visiting"),
        (15, "-^", "Cell 15: Free Parking"),
        (23, "-d", "Cell 23: Safe Corner (before Boardwalk)"),
    ]
    for pos, style, lbl in landmarks:
        vals = [V[solver.state_to_idx(pos, 0, m0, 0)] for m0 in range(1, M_scaled)]
        axes[1].plot(m0_dollars, vals, style, markersize=3.0, linewidth=1.7, markevery=3, label=lbl)
    axes[1].axhline(0.5, color="gray", linestyle=":", linewidth=1.1)
    axes[1].axvline(2000, color="#718096", linestyle="--", linewidth=1.0, alpha=0.7)
    axes[1].set_xlabel("Player 0 Cash $m_0$ ($m_1 = \\$4,000 - m_0$)")
    axes[1].set_ylabel("Optimal P0 Win Probability $V^*$")
    axes[1].set_title("B. Optimal Win Probability vs. Cash\n(61,152 States, Seed 13 Balanced Ownership)")
    axes[1].legend(fontsize=8, frameon=True)
    axes[1].grid(alpha=0.3)

    # Panel C: Monte Carlo Saddle-Point Verification at (GO, GO, $2000 vs $2000, P0 turn)
    mc = res["mc"]
    labels = ["Always-1\nvs Opt", "Always-2\nvs Opt", "Opt vs Opt\n(MC)", "Opt vs\nAlways-2", "Opt vs\nAlways-1"]
    rates = [mc["Always-1 vs Opt"], mc["Always-2 vs Opt"], mc["Opt vs Opt (MC)"], mc["Opt vs Always-2"], mc["Opt vs Always-1"]]
    colors = ["#c53030", "#dd6b20", "#2f855a", "#3182ce", "#2b6cb0"]
    bars = axes[2].bar(labels, rates, color=colors, width=0.6)
    axes[2].axhline(res["start_v"], color="#1a202c", linestyle="--", linewidth=1.4, label=f"Exact $V^* = {res['start_v']:.4f}$")
    axes[2].set_ylim(0.0, max(rates) + 0.12)
    axes[2].set_ylabel("Empirical P0 Win Rate (20k games)")
    axes[2].set_title("C. Saddle-Point Optimality on 28-Cell Board\nStart: (GO, GO, $\\$2,000$ vs $\\$2,000$, P0 Turn)")
    axes[2].legend(loc="upper left", fontsize=8.5)
    axes[2].grid(axis="y", alpha=0.3)
    for bar, r in zip(bars, rates):
        axes[2].text(bar.get_x() + bar.get_width()/2, r + 0.012, f"{r:.3f}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")

    fig.tight_layout()
    fig.savefig(out_dir / "real_world_28cell_monopoly.png", dpi=180, bbox_inches="tight")
    plt.close(fig)
    return res


def main() -> None:
    parser = argparse.ArgumentParser(description="Monopoly Final-State Optimal Dice Solver")
    parser.add_argument("--realworld", action="store_true", help="Run & render 28-cell real-world example")
    parser.add_argument("--out", type=str, default="Figures", help="Output directory for figures")
    args = parser.parse_args()

    if args.realworld:
        res = generate_real_world_figure(Path(args.out))
        print(f"28-Cell Real-World Monopoly (seed=13, $2000 vs $2000, GCD=${res['gcd']}):")
        print(f"  States |S| = {res['solver'].num_states:,}")
        print(f"  Solved in {res['elapsed']:.2f}s ({len(res['hist'])} VI sweeps, residual = {res['res']:.2e})")
        print(f"  Policy split: 1 die = {int(np.sum(res['pol']==1)):,} ({100*np.mean(res['pol']==1):.1f}%), 2 dice = {int(np.sum(res['pol']==2)):,} ({100*np.mean(res['pol']==2):.1f}%)")
        print(f"  Start (GO, GO, $2000 vs $2000, P0 turn): opt = {res['start_opt']} dice, V* = {res['start_v']:.5f}")
        print("  Monte Carlo (20k games):", {k: round(v, 4) for k, v in res["mc"].items()})
        print("  Owners (seed=13):", res["owners"])
    else:
        pens = (1, 0, 1, 0)
        owns = (0, 0, 1, 1)
        d = optimal_dice(pens, owns, pos0=0, pos1=2, money0=1, money1=1, turn=0, exact=True)
        p0, p1 = win_probabilities(pens, owns, pos0=0, pos1=2, money0=1, money1=1, turn=0, exact=True)
        print(f"Worked Example N=4, M=2 at (p0=0, p1=2, m0=1, m1=1, turn=0): opt={d}, P0={p0}, P1={p1}")


if __name__ == "__main__":
    main()
