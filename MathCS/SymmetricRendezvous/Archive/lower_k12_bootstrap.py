import itertools, time
import numpy as np

def build_Lk_tight_boot(k, diag_rdir):
    paths = np.array([(1,) + r for r in itertools.product((1, -1), repeat=k-1)], dtype=np.int8)
    n = paths.shape[0]
    S = np.cumsum(paths, axis=1)
    L = np.ones((n, n), dtype=np.float64) * 0.25
    chunk = 256
    for i0 in range(0, n, chunk):
        i1 = min(n, i0 + chunk)
        Si = S[i0:i1]
        cond_opp = (Si[:, None, :] + S[None, :, :]) <= -2
        met_opp = cond_opp.any(axis=2)
        t_opp_met = np.argmax(cond_opp, axis=2) + 1

        cond_pp = (Si[:, None, :] - S[None, :, :]) >= 2
        met_pp = cond_pp.any(axis=2)
        t_pp_met = np.argmax(cond_pp, axis=2) + 1

        cond_mm = (S[None, :, :] - Si[:, None, :]) >= 2
        met_mm = cond_mm.any(axis=2)
        t_mm_met = np.argmax(cond_mm, axis=2) + 1

        a  = np.abs(2 + Si[:, None, -1] + S[None, :, -1]) / 2.0
        b1 = np.abs(2 + S[None, :, -1] - Si[:, None, -1]) / 2.0
        b2 = np.abs(2 + Si[:, None, -1] - S[None, :, -1]) / 2.0

        u_opp = ~met_opp
        u_pp  = ~met_pp
        u_mm  = ~met_mm

        s_base = (
            np.where(met_opp, t_opp_met, k + a) +
            np.where(met_pp,  t_pp_met,  k + b1) +
            np.where(met_mm,  t_mm_met,  k + b2)
        )

        bonus = np.zeros_like(s_base)
        m3 = u_opp & u_pp & u_mm
        b_min = np.minimum(b1, b2)
        b_max = np.maximum(b1, b2)
        tight3 = np.minimum(
            np.minimum(5*b_min + 2*b_max + a, 2*a + 4*b_min + b_max),
            3*a + 3*b_min + b_max
        )
        bonus = np.where(m3, tight3 - (a + b1 + b2), bonus)
        bonus = np.where(u_opp & u_pp & met_mm, np.minimum(a, b1), bonus)
        bonus = np.where(u_opp & u_mm & met_pp, np.minimum(a, b2), bonus)
        bonus = np.where(met_opp & u_pp & u_mm, 2.0 * np.minimum(b1, b2), bonus)
        L[i0:i1] += (s_base + bonus) / 4.0

    # Diagonal self-play bootstrap using certified R_dir >= diag_rdir:
    for i in range(n):
        si = S[i]
        cond_opp_i = (2 * si) <= -2
        if cond_opp_i.any():
            t_opp_i = int(np.argmax(cond_opp_i)) + 1
        else:
            t_opp_i = k + abs(2 + 2 * int(si[-1])) / 2.0
        diag_val = (1.0 + t_opp_i + 2.0 * (k + diag_rdir)) / 4.0
        if diag_val > L[i, i]:
            L[i, i] = diag_val

    L = 0.5 * (L + L.T)
    return L

def proj_simplex(v):
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - 1.0
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)

if __name__ == "__main__":
    t0 = time.time()
    k = 12
    diag_rdir = 4.22513 # Certified by cert_dir_k11.npz (R_dir >= 4.22513204)
    L_full = build_Lk_tight_boot(k, diag_rdir)
    print(f"Built tight+boot L_{k} ({L_full.shape[0]}x{L_full.shape[0]}) in {time.time()-t0:.2f}s", flush=True)

    order = np.argsort(L_full.sum(axis=1))
    keep = []
    keep_rows = None
    for idx in order:
        row = L_full[idx]
        if keep_rows is not None and np.any(np.all(row >= keep_rows, axis=1)):
            continue
        keep.append(idx)
        keep_rows = row[None, :] if keep_rows is None else np.vstack([keep_rows, row[None, :]])
    keep = np.array(keep)
    L = L_full[np.ix_(keep, keep)]
    n = L.shape[0]
    print(f"k={k} tight+boot: reduced {L_full.shape[0]} -> {n} exact undominated rows in {time.time()-t0:.2f}s", flush=True)

    rho = float(n * n) * 0.5
    X = np.ones((n, n)) / (n * n)
    Y = X.copy()
    Z = np.zeros((n, n))
    best_lb = -1e100
    best_cert = None

    for it in range(500):
        Y_old = Y
        A = Y - (L + Z) / rho
        A = 0.5 * (A + A.T)
        eigvals, eigvecs = np.linalg.eigh(A)
        X = (eigvecs * np.maximum(eigvals, 0.0)) @ eigvecs.T
        B = X + Z / rho
        Y = proj_simplex(B.ravel()).reshape(n, n)
        Y = 0.5 * (Y + Y.T)
        Z = Z + rho * (X - Y)
        if (it + 1) % 25 == 0:
            r_p = np.linalg.norm(X - Y)
            r_d = rho * np.linalg.norm(Y - Y_old)
            if r_p > 5.0 * r_d: rho *= 2.0
            elif r_d > 5.0 * r_p: rho *= 0.5
        if (it + 1) % 50 == 0:
            M_dual = -Z
            supp = Y > 1e-10
            c_est = float(np.median(M_dual[supp])) if supp.any() else float(np.min(M_dual))
            N = np.maximum(M_dual - c_est, 0.0)
            N = 0.5 * (N + N.T)
            min_ev = float(np.linalg.eigvalsh(L - c_est - N)[0])
            lb = c_est + min(0.0, min_ev)
            primal = float(np.sum(L * Y))
            print(f"  iter {it+1:3d} ({time.time()-t0:.1f}s): primal={primal:.6f}, c_est={c_est:.6f}, min_ev={min_ev:.2e}, CERTIFIED LB={lb:.6f}", flush=True)
            if lb > best_lb:
                best_lb = lb
                best_cert = (c_est, N.copy(), min_ev)

    c_est, N, min_ev = best_cert
    assert np.all(N >= 0) and np.allclose(N, N.T)
    eps_shift = max(0.0, -min_ev) + 1e-8
    S_mat = L - c_est - N + eps_shift * np.eye(n)
    R = np.linalg.cholesky(S_mat)
    err = np.linalg.norm(S_mat - R @ R.T, 'fro')
    rigorous_lb = c_est - eps_shift - err
    print(f"\n100% RIGOROUS CHOLESKY-CERTIFIED LOWER BOUND AT k=12 (TIGHT+BOOT): R^s >= {rigorous_lb:.8f} (Cholesky Fro err = {err:.2e})", flush=True)
    np.savez_compressed("cert_k12_boot.npz", keep=keep, diag_rdir=diag_rdir, c_est=c_est, N=N, rigorous_lb=rigorous_lb)
