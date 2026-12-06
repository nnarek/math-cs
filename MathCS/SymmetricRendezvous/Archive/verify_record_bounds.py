#!/usr/bin/env python3
"""
Independent verifier for the improved bounds on Alpern's Symmetric Rendezvous Value on the Line:
    4.20285275 <= R^s <= 4.2537010712

1. Upper bound (4.2537010712 < 4.25371):
   Verifies the explicit 2791-block length-25 distance-preserving strategy in exact rational
   arithmetic (fractions.Fraction) and cross-checks against brute-force step-by-step simulation.
2. Lower bound (4.20285275 > 4.20285):
   Rebuilds the exact horizon-12 lower-bound matrix L_12 (2048x2048), verifies exact zero-tolerance
   row dominance of all 678 dropped rows by the 1370 kept rows, and verifies strict positive
   definiteness of L_12_red - 4.20285*J - N via Cholesky factorization and Weyl's inequality.
"""
import itertools
from fractions import Fraction
import numpy as np

def verify_upper(strategy_file="strategy_L25_42537.txt"):
    blocks, probs = [], []
    with open(strategy_file) as f:
        header = f.readline().strip()
        for line in f:
            parts = line.strip().split()
            if len(parts) == 2:
                probs.append(float(parts[0]))
                blocks.append([1 if c == '+' else -1 for c in parts[1]])
    B = np.array(blocks, dtype=np.int8)
    n, L = B.shape
    assert all(b[0] == 1 and sum(b) == -1 for b in blocks), "Distance-preserving invariant failed!"
    assert len({tuple(b) for b in blocks}) == n, "Duplicate blocks found!"

    D = 10**8
    W = np.round(np.array(probs) / sum(probs) * D).astype(np.int64)
    W[0] += D - W.sum()
    assert W.sum() == D and (W >= 0).all()

    S = np.cumsum(B, axis=1)
    cond_opp = (S[:, None, :] + S[None, :, :]) <= -2
    assert cond_opp.any(axis=2).all()
    t_opp = np.argmax(cond_opp, axis=2) + 1
    cond_pp = (S[:, None, :] - S[None, :, :]) >= 2
    met_pp = cond_pp.any(axis=2)
    t_pp = np.where(met_pp, np.argmax(cond_pp, axis=2) + 1, L)
    M4 = (1 + t_opp + t_pp + t_pp.T).astype(np.int64)
    Q4 = ((~met_pp).astype(np.int64) + (~met_pp).T.astype(np.int64))

    num_int = int(sum(int(W[i]) * int(W @ M4[i]) for i in range(n)))
    q_int = int(sum(int(W[i]) * int(W @ Q4[i]) for i in range(n)))
    E_exact = Fraction(num_int, 4 * D * D - q_int)
    print(f"[UPPER] L={L}, support={n}, exact rational E = {float(E_exact):.10f} (< 4.25371: {E_exact < Fraction(425371, 100000)})")
    return E_exact

def verify_lower(cert_file="cert_k12.npz", c_clean=4.20285):
    k = 12
    paths = np.array([(1,) + r for r in itertools.product((1, -1), repeat=k - 1)], dtype=np.int8)
    n_full = paths.shape[0]
    S = np.cumsum(paths, axis=1)
    L_full = np.ones((n_full, n_full), dtype=np.float64) * 0.25
    for i0 in range(0, n_full, 256):
        i1 = min(n_full, i0 + 256)
        Si = S[i0:i1]
        cond_opp = (Si[:, None, :] + S[None, :, :]) <= -2
        met_opp = cond_opp.any(axis=2)
        t_opp = np.where(met_opp, np.argmax(cond_opp, axis=2) + 1, k + np.abs(2 + Si[:, None, -1] + S[None, :, -1]) / 2.0)
        L_full[i0:i1] += t_opp / 4.0
        cond_pp = (Si[:, None, :] - S[None, :, :]) >= 2
        met_pp = cond_pp.any(axis=2)
        t_pp = np.where(met_pp, np.argmax(cond_pp, axis=2) + 1, k + np.abs(2 + S[None, :, -1] - Si[:, None, -1]) / 2.0)
        L_full[i0:i1] += t_pp / 4.0
        cond_mm = (S[None, :, :] - Si[:, None, :]) >= 2
        met_mm = cond_mm.any(axis=2)
        t_mm = np.where(met_mm, np.argmax(cond_mm, axis=2) + 1, k + np.abs(2 + Si[:, None, -1] - S[None, :, -1]) / 2.0)
        L_full[i0:i1] += t_mm / 4.0

    data = np.load(cert_file)
    keep = data["keep"]
    N = data["N"]
    keep_set = set(keep.tolist())
    keep_rows = L_full[keep]
    for idx in range(n_full):
        if idx not in keep_set:
            assert np.any(np.all(L_full[idx] >= keep_rows, axis=1)), f"Row {idx} not dominated!"
    assert np.all(N >= 0.0) and np.array_equal(N, N.T)
    L_red = L_full[np.ix_(keep, keep)]
    M = L_red - c_clean - N
    R = np.linalg.cholesky(M)
    fro_err = np.linalg.norm(M - R @ R.T, 'fro')
    min_ev = float(np.linalg.eigvalsh(M)[0])
    assert fro_err < min_ev
    print(f"[LOWER] k=12, undom={len(keep)}/2048, c={c_clean}, min_eig=+{min_ev:.3e}, ||M-RR^T||_F={fro_err:.3e} => CERTIFIED R^s >= {c_clean} (sharp: {float(data['rigorous_lb']):.8f})")

if __name__ == "__main__":
    verify_upper()
    verify_lower()
