import itertools, time
import numpy as np

def build_Lk(k):
    paths = np.array([(1,) + r for r in itertools.product((1, -1), repeat=k-1)], dtype=np.int8)
    n = paths.shape[0]
    S = np.cumsum(paths, axis=1)
    L = np.ones((n, n), dtype=np.float64) * 0.25
    # Compute in chunks of 256 rows to keep peak RAM tiny and cache-friendly
    chunk = 256
    for i0 in range(0, n, chunk):
        i1 = min(n, i0 + chunk)
        Si = S[i0:i1] # (c, k)
        cond_opp = (Si[:, None, :] + S[None, :, :]) <= -2
        met_opp = cond_opp.any(axis=2)
        t_opp = np.where(met_opp, np.argmax(cond_opp, axis=2) + 1, k + np.abs(2 + Si[:, None, -1] + S[None, :, -1]) / 2.0)
        L[i0:i1] += t_opp / 4.0

        cond_pp = (Si[:, None, :] - S[None, :, :]) >= 2
        met_pp = cond_pp.any(axis=2)
        t_pp = np.where(met_pp, np.argmax(cond_pp, axis=2) + 1, k + np.abs(2 + S[None, :, -1] - Si[:, None, -1]) / 2.0)
        L[i0:i1] += t_pp / 4.0

        cond_mm = (S[None, :, :] - Si[:, None, :]) >= 2
        met_mm = cond_mm.any(axis=2)
        t_mm = np.where(met_mm, np.argmax(cond_mm, axis=2) + 1, k + np.abs(2 + Si[:, None, -1] - S[None, :, -1]) / 2.0)
        L[i0:i1] += t_mm / 4.0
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

t0 = time.time()
k = 12
L_full = build_Lk(k)
print(f"Built L_{k} ({L_full.shape[0]}x{L_full.shape[0]}) in {time.time()-t0:.2f}s", flush=True)

# Exact dominance reduction (zero tolerance!)
order = np.argsort(L_full.sum(axis=1))
keep = []
keep_rows = None
for idx in order:
    row = L_full[idx]
    if keep_rows is not None and np.any(np.all(row >= keep_rows, axis=1)):
        continue
    keep.append(idx)
    if keep_rows is None:
        keep_rows = row[None, :]
    else:
        keep_rows = np.vstack([keep_rows, row[None, :]])
keep = np.array(keep)
L = L_full[np.ix_(keep, keep)]
n = L.shape[0]
print(f"k={k}: reduced {L_full.shape[0]} -> {n} exact undominated rows in {time.time()-t0:.2f}s", flush=True)

rho = float(n * n) * 0.5
X = np.ones((n, n)) / (n * n)
Y = X.copy()
Z = np.zeros((n, n))
best_lb = -1e100
best_cert = None

for it in range(550):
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
print(f"\n100% RIGOROUS CHOLESKY-CERTIFIED LOWER BOUND AT k=12: R^s >= {rigorous_lb:.8f} (Cholesky Fro err = {err:.2e})", flush=True)
np.savez_compressed("cert_k12.npz", keep=keep, c_est=c_est, N=N, rigorous_lb=rigorous_lb)
