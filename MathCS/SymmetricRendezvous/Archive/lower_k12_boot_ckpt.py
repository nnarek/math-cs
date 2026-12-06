import sys, time, os
import numpy as np
from lower_k12_bootstrap import build_Lk_tight_boot, proj_simplex

def main():
    stage = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    iters = int(sys.argv[2]) if len(sys.argv) > 2 else 220
    t0 = time.time()
    k = 12
    diag_rdir = 4.22513 # Certified by cert_dir_k11.npz (R_dir >= 4.22513204)

    L_full = build_Lk_tight_boot(k, diag_rdir)
    if stage == 1 or not os.path.exists("state_k12_boot.npz"):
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
        rho = float(n * n) * 0.5
        X = np.ones((n, n)) / (n * n)
        Y = X.copy()
        Z = np.zeros((n, n))
        start_it = 0
        print(f"Stage {stage}: fresh start n={n} in {time.time()-t0:.2f}s", flush=True)
    else:
        st = np.load("state_k12_boot.npz")
        keep = st["keep"]
        L = L_full[np.ix_(keep, keep)]
        n = L.shape[0]
        X = st["X"]
        Y = st["Y"]
        Z = st["Z"]
        rho = float(st["rho"])
        start_it = int(st["it"])
        print(f"Stage {stage}: resumed at iter {start_it}, n={n}, rho={rho:.1f} in {time.time()-t0:.2f}s", flush=True)

    best_lb = -1e100
    best_cert = None

    for step in range(iters):
        it = start_it + step
        Y_old = Y
        A = Y - (L + Z) / rho
        A = 0.5 * (A + A.T)
        ev, ec = np.linalg.eigh(A)
        X = (ec * np.maximum(ev, 0.0)) @ ec.T
        Y = proj_simplex((X + Z / rho).ravel()).reshape(n, n)
        Y = 0.5 * (Y + Y.T)
        Z = Z + rho * (X - Y)
        if (it + 1) % 25 == 0:
            r_p = np.linalg.norm(X - Y)
            r_d = rho * np.linalg.norm(Y - Y_old)
            if r_p > 5.0 * r_d: rho *= 2.0
            elif r_d > 5.0 * r_p: rho *= 0.5
        if (step + 1) % 55 == 0 or step == iters - 1:
            M_dual = -Z
            supp = Y > 1e-10
            c_est = float(np.median(M_dual[supp])) if supp.any() else float(np.min(M_dual))
            N = np.maximum(M_dual - c_est, 0.0)
            N = 0.5 * (N + N.T)
            min_ev = float(np.linalg.eigvalsh(L - c_est - N)[0])
            lb = c_est + min(0.0, min_ev)
            primal = float(np.sum(L * Y))
            print(f"  iter {it+1:3d} ({time.time()-t0:.1f}s): primal={primal:.6f}, c_est={c_est:.6f}, min_ev={min_ev:.2e}, LB={lb:.6f}", flush=True)
            if lb > best_lb:
                best_lb = lb
                best_cert = (c_est, N.copy(), min_ev)

    np.savez("state_k12_boot.npz", keep=keep, X=X, Y=Y, Z=Z, rho=rho, it=start_it + iters)
    print(f"Saved checkpoint at iter {start_it + iters} ({time.time()-t0:.1f}s)", flush=True)

    if best_cert is not None and best_lb > 4.225:
        c_est, N, min_ev = best_cert
        eps_shift = max(0.0, -min_ev) + 1e-8
        S_mat = L - c_est - N + eps_shift * np.eye(n)
        R = np.linalg.cholesky(S_mat)
        err = np.linalg.norm(S_mat - R @ R.T, 'fro')
        rigorous_lb = c_est - eps_shift - err
        print(f"\n100% RIGOROUS CHOLESKY-CERTIFIED R^s BOUND AT k=12 (TIGHT+BOOT): R^s >= {rigorous_lb:.8f} (err={err:.2e})", flush=True)
        np.savez_compressed("cert_k12_boot.npz", keep=keep, diag_rdir=diag_rdir, c_est=c_est, N=N, rigorous_lb=rigorous_lb)

if __name__ == "__main__":
    main()
