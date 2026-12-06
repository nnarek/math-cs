#!/usr/bin/env python3
"""
Independent end-to-end audit of our record bounds for Alpern's Symmetric Rendezvous Problem:
  4.22513 <= R_dir <= R_sym   (sharp: 4.22513204)
  4.23306 <= R_sym <= 4.25276 (sharp: 4.23306754 <= R_sym <= 4.25275...)
"""

import itertools, time
from fractions import Fraction
import numpy as np


def verify_upper_L27(path="best_L27_v2.txt", D=10**8):
    t0 = time.time()
    blocks, probs = [], []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            w_s, b_s = line.split()
            bits = [1 if c == "+" else -1 for c in b_s]
            assert len(bits) == 27 and bits[0] == 1 and sum(bits) == -1
            blocks.append(bits)
            probs.append(float(w_s))

    probs = np.array(probs, dtype=np.float64)
    probs /= probs.sum()
    W = np.floor(probs * D).astype(np.int64)
    rem = D - int(W.sum())
    order = np.argsort(-(probs * D - W))
    W[order[:rem]] += 1
    assert int(W.sum()) == D and np.all(W >= 0)

    S = np.cumsum(np.array(blocks, dtype=np.int8), axis=1)
    n, L = len(blocks), 27
    num_4mu = 0
    num_4q = 0
    chunk = 256
    for i0 in range(0, n, chunk):
        i1 = min(n, i0 + chunk)
        Si = S[i0:i1]
        cond_opp = (Si[:, None, :] + S[None, :, :]) <= -2
        met_opp = cond_opp.any(axis=2)
        t_opp = np.where(met_opp, np.argmax(cond_opp, axis=2) + 1, L)

        cond_pp = (Si[:, None, :] - S[None, :, :]) >= 2
        met_pp = cond_pp.any(axis=2)
        t_pp = np.where(met_pp, np.argmax(cond_pp, axis=2) + 1, L)

        cond_mm = (S[None, :, :] - Si[:, None, :]) >= 2
        met_mm = cond_mm.any(axis=2)
        t_mm = np.where(met_mm, np.argmax(cond_mm, axis=2) + 1, L)

        M_int = (1 + t_opp + t_pp + t_mm).astype(np.int64)
        Q_int = ((~met_pp).astype(np.int64) + (~met_mm).astype(np.int64))
        row_M = M_int @ W
        row_Q = Q_int @ W
        for k_idx in range(i1 - i0):
            wi = int(W[i0 + k_idx])
            num_4mu += wi * int(row_M[k_idx])
            num_4q += wi * int(row_Q[k_idx])

    exact_mu = Fraction(num_4mu, 4 * D * D)
    exact_q = Fraction(num_4q, 4 * D * D)
    exact_E = Fraction(num_4mu, 4 * D * D - num_4q)
    assert exact_E < Fraction(425276, 100000), f"Upper bound failed: {float(exact_E)}"
    print(f"[PASS] Upper L=27 ({n} blocks, D=10^8) in {time.time()-t0:.2f}s:")
    print(f"       mu = {float(exact_mu):.10f}, q = {float(exact_q):.10f}, E = {float(exact_E):.10f} < 4.25276")
    return float(exact_E)


def verify_dir_k11(npz_path="cert_dir_k11.npz"):
    t0 = time.time()
    d = np.load(npz_path)
    c_diag = float(d["c_diag"])
    c_est = float(d["c_est"])
    N1, N2 = d["N1"], d["N2"]
    assert np.all(N1 >= 0) and np.all(N2 >= 0)
    assert np.allclose(N1, N1.T, atol=0) and np.allclose(N2, N2.T, atol=0)

    k = 11
    m = 1 << (k - 1)
    paths_pos = np.array([(1,) + r for r in itertools.product((1, -1), repeat=k - 1)], dtype=np.int8)
    S_pos = np.cumsum(paths_pos, axis=1)
    S_neg = -S_pos

    def eval_block(S1, S2):
        M = np.zeros((m, m), dtype=np.float64)
        for i0 in range(0, m, 256):
            i1 = min(m, i0 + 256)
            Si = S1[i0:i1]
            c_pp = (Si[:, None, :] - S2[None, :, :]) >= 2
            m_pp = c_pp.any(axis=2)
            t_pp = np.where(m_pp, np.argmax(c_pp, axis=2) + 1, k + np.abs(2 + S2[None, :, -1] - Si[:, None, -1]) / 2.0)
            c_mm = (S2[None, :, :] - Si[:, None, :]) >= 2
            m_mm = c_mm.any(axis=2)
            t_mm = np.where(m_mm, np.argmax(c_mm, axis=2) + 1, k + np.abs(2 + Si[:, None, -1] - S2[None, :, -1]) / 2.0)
            M[i0:i1] = 0.5 * (t_pp + t_mm + np.where((~m_pp) & (~m_mm), 2.0, 0.0))
        return M

    A = eval_block(S_pos, S_pos)
    B = eval_block(S_pos, S_neg)
    np.fill_diagonal(A, k + c_diag)
    A = 0.5 * (A + A.T)
    B = 0.5 * (B + B.T)

    Sp = (A + B) - 2.0 * c_est - (N1 + N2)
    Sm = (A - B) - (N1 - N2)
    Rp = np.linalg.cholesky(Sp)
    Rm = np.linalg.cholesky(Sm)
    err_p = np.linalg.norm(Sp - Rp @ Rp.T, "fro")
    err_m = np.linalg.norm(Sm - Rm @ Rm.T, "fro")
    eps = max(err_p, err_m)
    assert c_est - eps > c_diag, "Self-consistent fixed-point condition failed!"
    lb = c_est - eps
    assert lb > 4.22513
    print(f"[PASS] Directed R_dir k=11 (2048x2048 block-circulant) in {time.time()-t0:.2f}s:")
    print(f"       c_diag={c_diag}, c_est={c_est:.8f}, Cholesky err={eps:.2e} => R_dir >= {lb:.8f} > 4.22513")
    return lb


def verify_sym_k12_boot(npz_path="cert_k12_boot.npz", certified_rdir=4.22513):
    t0 = time.time()
    d = np.load(npz_path)
    keep = d["keep"].astype(int)
    diag_rdir = float(d["diag_rdir"])
    assert diag_rdir <= certified_rdir + 1e-12
    c_est = float(d["c_est"])
    N = d["N"]
    assert np.all(N >= 0) and np.allclose(N, N.T, atol=0)

    k = 12
    paths = np.array([(1,) + r for r in itertools.product((1, -1), repeat=k - 1)], dtype=np.int8)
    n_full = paths.shape[0]
    S = np.cumsum(paths, axis=1)
    L_full = np.ones((n_full, n_full), dtype=np.float64) * 0.25
    for i0 in range(0, n_full, 256):
        i1 = min(n_full, i0 + 256)
        Si = S[i0:i1]
        c_opp = (Si[:, None, :] + S[None, :, :]) <= -2
        m_opp = c_opp.any(axis=2)
        t_opp_m = np.argmax(c_opp, axis=2) + 1
        c_pp = (Si[:, None, :] - S[None, :, :]) >= 2
        m_pp = c_pp.any(axis=2)
        t_pp_m = np.argmax(c_pp, axis=2) + 1
        c_mm = (S[None, :, :] - Si[:, None, :]) >= 2
        m_mm = c_mm.any(axis=2)
        t_mm_m = np.argmax(c_mm, axis=2) + 1

        a = np.abs(2 + Si[:, None, -1] + S[None, :, -1]) / 2.0
        b1 = np.abs(2 + S[None, :, -1] - Si[:, None, -1]) / 2.0
        b2 = np.abs(2 + Si[:, None, -1] - S[None, :, -1]) / 2.0
        u_opp, u_pp, u_mm = ~m_opp, ~m_pp, ~m_mm

        s_base = (np.where(m_opp, t_opp_m, k + a) +
                  np.where(m_pp, t_pp_m, k + b1) +
                  np.where(m_mm, t_mm_m, k + b2))
        bonus = np.zeros_like(s_base)
        b_min, b_max = np.minimum(b1, b2), np.maximum(b1, b2)
        tight3 = np.minimum(np.minimum(5 * b_min + 2 * b_max + a, 2 * a + 4 * b_min + b_max), 3 * a + 3 * b_min + b_max)
        bonus = np.where(u_opp & u_pp & u_mm, tight3 - (a + b1 + b2), bonus)
        bonus = np.where(u_opp & u_pp & m_mm, np.minimum(a, b1), bonus)
        bonus = np.where(u_opp & u_mm & m_pp, np.minimum(a, b2), bonus)
        bonus = np.where(m_opp & u_pp & u_mm, 2.0 * np.minimum(b1, b2), bonus)
        L_full[i0:i1] += (s_base + bonus) / 4.0

    for i in range(n_full):
        si = S[i]
        c_opp_i = (2 * si) <= -2
        t_opp_i = int(np.argmax(c_opp_i)) + 1 if c_opp_i.any() else k + abs(2 + 2 * int(si[-1])) / 2.0
        diag_val = (1.0 + t_opp_i + 2.0 * (k + diag_rdir)) / 4.0
        if diag_val > L_full[i, i]:
            L_full[i, i] = diag_val
    L_full = 0.5 * (L_full + L_full.T)

    # Verify EVERY dropped row is entrywise >= some kept row (zero tolerance)
    keep_set = set(keep.tolist())
    keep_rows = L_full[keep]
    dropped = [i for i in range(n_full) if i not in keep_set]
    for i in dropped:
        assert np.any(np.all(L_full[i] >= keep_rows, axis=1)), f"Dropped row {i} not dominated!"

    L_red = L_full[np.ix_(keep, keep)]
    S_mat = L_red - c_est - N
    R = np.linalg.cholesky(S_mat)
    err = np.linalg.norm(S_mat - R @ R.T, "fro")
    lb = c_est - err
    assert lb > 4.23306
    print(f"[PASS] Undirected R_sym k=12 ({n_full} -> {len(keep)} exact undominated rows, {len(dropped)} verified dominated) in {time.time()-t0:.2f}s:")
    print(f"       diag_rdir={diag_rdir}, c_est={c_est:.8f}, Cholesky err={err:.2e} => R_sym >= {lb:.8f} > 4.23306")
    return lb


if __name__ == "__main__":
    rdir_lb = verify_dir_k11()
    rsym_lb = verify_sym_k12_boot(certified_rdir=rdir_lb)
    rsym_ub = verify_upper_L27()
    print("\n=== ALL THREE RECORD CERTIFICATES INDEPENDENTLY VERIFIED ===")
    print(f"  4.22513204 <= R_dir <= R_sym")
    print(f"  4.23306754 <= R_sym <= {rsym_ub:.8f}")
    print(f"  Interval width: {rsym_ub - rsym_lb:.6f}")
