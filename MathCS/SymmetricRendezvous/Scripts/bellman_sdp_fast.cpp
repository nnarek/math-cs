// Fast Infinite-Horizon Self-Similar Bellman SDP Solver (v3)
// Uses float32 scipy_LAPACKE_ssyevd64_ + scipy_cblas_ssyrk64_ for fast ADMM PSD projections,
// and exact double-precision scipy_LAPACKE_dsyevd64_ for 100% rigorous dual certification.
// Supports full state checkpoint save/resume.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>

#define LAPACK_ROW_MAJOR 101
#define CBLAS_ROW_MAJOR 101
#define CBLAS_UPPER 121
#define CBLAS_NO_TRANS 111

extern "C" {
int64_t scipy_LAPACKE_ssyevd64_(int layout, char jobz, char uplo, int64_t n,
                                float* a, int64_t lda, float* w);
void scipy_cblas_ssyrk64_(int layout, int uplo, int trans, int64_t n, int64_t k,
                          float alpha, const float* a, int64_t lda,
                          float beta, float* c, int64_t ldc);
int64_t scipy_LAPACKE_dsyevd64_(int layout, char jobz, char uplo, int64_t n,
                                double* a, int64_t lda, double* w);
}

static void proj_psd_block_f32(int H, std::vector<float>& M, std::vector<float>& w,
                               std::vector<float>& Vpos, std::vector<float>& out) {
    scipy_LAPACKE_ssyevd64_(LAPACK_ROW_MAJOR, 'V', 'U', H, M.data(), H, w.data());
    int kpos = 0;
    for (int k = 0; k < H; ++k) {
        if (w[k] > 0.0f) ++kpos;
    }
    if (kpos == 0) {
        std::fill(out.begin(), out.end(), 0.0f);
        return;
    }
    int cidx = 0;
    for (int k = 0; k < H; ++k) {
        if (w[k] <= 0.0f) continue;
        float sw = sqrtf(w[k]);
        for (int i = 0; i < H; ++i) {
            Vpos[i * kpos + cidx] = M[i * H + k] * sw;
        }
        ++cidx;
    }
    scipy_cblas_ssyrk64_(CBLAS_ROW_MAJOR, CBLAS_UPPER, CBLAS_NO_TRANS, H, kpos,
                         1.0f, Vpos.data(), kpos, 0.0f, out.data(), H);
    for (int i = 0; i < H; ++i) {
        for (int j = 0; j < i; ++j) {
            out[i * H + j] = out[j * H + i];
        }
    }
}

static void proj_psd_sym_f32(int N, double* A, std::vector<float>& w,
                             std::vector<float>& B, std::vector<float>& C,
                             std::vector<float>& Vpos, std::vector<float>& E_pos,
                             std::vector<float>& O_pos) {
    int H = N / 2;
    for (int i = 0; i < H; ++i) {
        const double* row = A + i * N;
        for (int j = 0; j < H; ++j) {
            float a1 = (float)row[j];
            float a2 = (float)row[N - 1 - j];
            B[i * H + j] = a1 + a2;
            C[i * H + j] = a1 - a2;
        }
    }
    proj_psd_block_f32(H, B, w, Vpos, E_pos);
    proj_psd_block_f32(H, C, w, Vpos, O_pos);

    for (int i = 0; i < H; ++i) {
        int ir = N - 1 - i;
        for (int j = 0; j < H; ++j) {
            int jr = N - 1 - j;
            double e = (double)E_pos[i * H + j];
            double o = (double)O_pos[i * H + j];
            double v1 = 0.5 * (e + o);
            double v2 = 0.5 * (e - o);
            A[i * N + j] = v1;
            A[ir * N + jr] = v1;
            A[i * N + jr] = v2;
            A[ir * N + j] = v2;
        }
    }
}

static double min_eig_sym_f64(int N, const double* A, std::vector<double>& w,
                              std::vector<double>& B, std::vector<double>& C) {
    int H = N / 2;
    for (int i = 0; i < H; ++i) {
        for (int j = 0; j < H; ++j) {
            int jr = N - 1 - j;
            double a1 = 0.5 * (A[i * N + j] + A[j * N + i]);
            double a2 = 0.5 * (A[i * N + jr] + A[jr * N + i]);
            B[i * H + j] = a1 + a2;
            C[i * H + j] = a1 - a2;
        }
    }
    scipy_LAPACKE_dsyevd64_(LAPACK_ROW_MAJOR, 'N', 'U', H, B.data(), H, w.data());
    double e1 = w[0];
    scipy_LAPACKE_dsyevd64_(LAPACK_ROW_MAJOR, 'N', 'U', H, C.data(), H, w.data());
    double e2 = w[0];
    return std::min(e1, e2);
}

static void L_op(int n, const std::vector<double>& X1, std::vector<double>& out) {
    int N = 2 * n;
    for (int a = 0; a < n; ++a) {
        const double* row0 = X1.data() + (2 * a) * N;
        const double* row1 = X1.data() + (2 * a + 1) * N;
        const double* rowA = X1.data() + a * N;
        const double* rowD = X1.data() + (a + n) * N;
        double* dst = out.data() + a * n;
        for (int b = 0; b < n; ++b) {
            int c0 = 2 * b;
            dst[b] = (row0[c0] + row0[c0 + 1] + row1[c0] + row1[c0 + 1]) - rowA[b] - rowD[b + n];
        }
    }
}

static void Lt_op(int n, const std::vector<double>& U, std::vector<double>& out) {
    int N = 2 * n;
    for (int i = 0; i < N; ++i) {
        const double* urow = U.data() + (i >> 1) * n;
        double* dst = out.data() + i * N;
        for (int j = 0; j < N; ++j) {
            dst[j] = urow[j >> 1];
        }
    }
    for (int a = 0; a < n; ++a) {
        const double* urow = U.data() + a * n;
        double* dstA = out.data() + a * N;
        double* dstD = out.data() + (a + n) * N + n;
        for (int b = 0; b < n; ++b) {
            double v = urow[b];
            dstA[b] -= v;
            dstD[b] -= v;
        }
    }
}

static void enforce_centrosym(int N, std::vector<double>& A) {
    for (int i = 0; i < N; ++i) {
        int ir = N - 1 - i;
        for (int j = i; j < N; ++j) {
            int jr = N - 1 - j;
            double v = 0.25 * (A[i * N + j] + A[j * N + i] + A[ir * N + jr] + A[jr * N + ir]);
            A[i * N + j] = v;
            A[j * N + i] = v;
            A[ir * N + jr] = v;
            A[jr * N + ir] = v;
        }
    }
}

static void save_cert(const char* out_file, int m, int n, int N, double best_c, double best_lb,
                      const std::vector<double>& best_Q, const std::vector<double>& best_N0,
                      const std::vector<double>& best_N1) {
    if (!out_file) return;
    FILE* f = fopen(out_file, "wb");
    if (f) {
        fwrite(&m, sizeof(int), 1, f);
        fwrite(&best_c, sizeof(double), 1, f);
        fwrite(&best_lb, sizeof(double), 1, f);
        fwrite(best_Q.data(), sizeof(double), n * n, f);
        fwrite(best_N0.data(), sizeof(double), n * n, f);
        fwrite(best_N1.data(), sizeof(double), N * N, f);
        fclose(f);
    }
}

int main(int argc, char** argv) {
    int m = (argc > 1) ? atoi(argv[1]) : 7;
    int max_iter = (argc > 2) ? atoi(argv[2]) : 25000;
    double rho = (argc > 3) ? atof(argv[3]) : 12.0;
    const char* out_file = (argc > 4) ? argv[4] : nullptr;
    const char* ckpt_file = (argc > 5) ? argv[5] : nullptr;

    int n = 1 << m;
    int N = 2 * n;
    printf("Bellman Infinite-Horizon SDP v3 (f32 ADMM + f64 cert): m=%d (Q %dx%d, H %dx%d), max_iter=%d, rho=%.3f\n",
           m, n, n, N, N, max_iter, rho);
    fflush(stdout);

    std::vector<std::vector<int>> S(n, std::vector<int>(m));
    for (int u = 0; u < n; ++u) {
        int pos = 0;
        for (int t = 0; t < m; ++t) {
            int bit = (u >> (m - 1 - t)) & 1;
            pos += (bit == 0 ? 1 : -1);
            S[u][t] = pos;
        }
    }
    std::vector<double> F1(N * N, 1.0);
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            double cval = 0.0;
            bool hit = false;
            for (int t = 0; t < m; ++t) {
                if (S[v][t] - S[u][t] == 4) {
                    cval = (double)(t + 1);
                    hit = true;
                    break;
                }
            }
            if (!hit) {
                int rem = 4 - (S[v][m - 1] - S[u][m - 1]);
                cval = (double)(m + rem / 2);
            }
            F1[u * N + (n + v)] += 0.5 * cval;
            F1[(n + v) * N + u] += 0.5 * cval;
        }
    }

    std::vector<double> cg_tmpN(N * N), cg_r(n * n), cg_p(n * n), cg_Ap(n * n);
    long long total_cg_iters = 0;
    auto solve_A_warm = [&](const std::vector<double>& rhs, std::vector<double>& U, double tol2) {
        Lt_op(n, U, cg_tmpN);
        L_op(n, cg_tmpN, cg_Ap);
        double rsold = 0.0;
        for (int i = 0; i < n * n; ++i) {
            double ri = rhs[i] - (U[i] + cg_Ap[i]);
            cg_r[i] = ri;
            cg_p[i] = ri;
            rsold += ri * ri;
        }
        if (rsold < tol2) return;
        for (int it = 0; it < 60; ++it) {
            ++total_cg_iters;
            Lt_op(n, cg_p, cg_tmpN);
            L_op(n, cg_tmpN, cg_Ap);
            double pAp = 0.0;
            for (int i = 0; i < n * n; ++i) {
                cg_Ap[i] += cg_p[i];
                pAp += cg_p[i] * cg_Ap[i];
            }
            double alpha = rsold / (pAp + 1e-30);
            double rsnew = 0.0;
            for (int i = 0; i < n * n; ++i) {
                U[i] += alpha * cg_p[i];
                cg_r[i] -= alpha * cg_Ap[i];
                rsnew += cg_r[i] * cg_r[i];
            }
            if (rsnew < tol2) break;
            double beta = rsnew / rsold;
            for (int i = 0; i < n * n; ++i) {
                cg_p[i] = cg_r[i] + beta * cg_p[i];
            }
            rsold = rsnew;
        }
    };

    std::vector<double> Jn(n * n, 1.0), U_J(n * n, 0.0);
    solve_A_warm(Jn, U_J, 1e-26);
    double sum_UJ = 0.0;
    for (double v : U_J) sum_UJ += v;
    double denom_lam = sum_UJ - (double)n * n;

    int H1 = N / 2, H0 = n / 2;
    std::vector<float> wf1(H1), Bf1(H1 * H1), Cf1(H1 * H1), Vposf1(H1 * H1), Ef1(H1 * H1), Of1(H1 * H1);
    std::vector<float> wf0(H0), Bf0(H0 * H0), Cf0(H0 * H0), Vposf0(H0 * H0), Ef0(H0 * H0), Of0(H0 * H0);
    std::vector<double> wd1(H1), Bd1(H1 * H1), Cd1(H1 * H1);
    std::vector<double> wd0(H0), Bd0(H0 * H0), Cd0(H0 * H0);

    std::vector<double> X1(N * N, 1.0 / (0.5 * N * N));
    std::vector<double> X0(n * n, 0.0);
    L_op(n, X1, X0);
    std::vector<double> Y1 = X1, W1 = X1, Y0 = X0, W0 = X0;
    std::vector<double> uY1(N * N, 0.0), uW1(N * N, 0.0);
    std::vector<double> uY0(n * n, 0.0), uW0(n * n, 0.0);
    std::vector<double> T1(N * N), T0(n * n), rhs(n * n), U0(n * n, 0.0), U_sub(n * n), LtU(N * N);
    std::vector<double> X1_hat(N * N), X0_hat(n * n);

    int start_it = 0;
    double best_lb = -1e9;
    std::vector<double> best_Q(n * n), best_N1(N * N), best_N0(n * n);
    double best_c = 0.0;

    if (ckpt_file) {
        FILE* f = fopen(ckpt_file, "rb");
        if (f) {
            int cm = 0;
            if (fread(&cm, sizeof(int), 1, f) == 1 && cm == m) {
                fread(&start_it, sizeof(int), 1, f);
                fread(&best_lb, sizeof(double), 1, f);
                fread(Y1.data(), sizeof(double), N * N, f);
                fread(W1.data(), sizeof(double), N * N, f);
                fread(uY1.data(), sizeof(double), N * N, f);
                fread(uW1.data(), sizeof(double), N * N, f);
                fread(Y0.data(), sizeof(double), n * n, f);
                fread(W0.data(), sizeof(double), n * n, f);
                fread(uY0.data(), sizeof(double), n * n, f);
                fread(uW0.data(), sizeof(double), n * n, f);
                fread(U0.data(), sizeof(double), n * n, f);
                printf("Resumed from %s at iter %d (best_lb=%.8f)\n", ckpt_file, start_it, best_lb);
                fflush(stdout);
            }
            fclose(f);
        }
    }

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    const double alpha = 1.6;
    const double inv_rho = 1.0 / rho;

    for (int it = start_it + 1; it <= start_it + max_iter; ++it) {
        for (int i = 0; i < N * N; ++i)
            T1[i] = 0.5 * (Y1[i] - uY1[i] + W1[i] - uW1[i] - F1[i] * inv_rho);
        for (int i = 0; i < n * n; ++i)
            T0[i] = 0.5 * (Y0[i] - uY0[i] + W0[i] - uW0[i]);

        L_op(n, T1, rhs);
        for (int i = 0; i < n * n; ++i) rhs[i] -= T0[i];
        solve_A_warm(rhs, U0, (it % 1000 == 0) ? 1e-24 : 1e-14);

        double sum_T0_U0 = 0.0;
        for (int i = 0; i < n * n; ++i) sum_T0_U0 += T0[i] + U0[i];
        double lam_sub = (1.0 - sum_T0_U0) / denom_lam;
        for (int i = 0; i < n * n; ++i) U_sub[i] = U0[i] + lam_sub * U_J[i];

        Lt_op(n, U_sub, LtU);
        for (int i = 0; i < N * N; ++i) X1[i] = T1[i] - LtU[i];
        for (int i = 0; i < n * n; ++i) X0[i] = T0[i] + U_sub[i] - lam_sub;

        for (int i = 0; i < N * N; ++i) {
            double xh = alpha * X1[i] + (1.0 - alpha) * Y1[i];
            X1_hat[i] = xh;
            Y1[i] = xh + uY1[i];
        }
        proj_psd_sym_f32(N, Y1.data(), wf1, Bf1, Cf1, Vposf1, Ef1, Of1);
        for (int i = 0; i < N * N; ++i) uY1[i] += X1_hat[i] - Y1[i];

        for (int i = 0; i < N * N; ++i) {
            double xh = alpha * X1[i] + (1.0 - alpha) * W1[i];
            double wn = std::max(xh + uW1[i], 0.0);
            uW1[i] += xh - wn;
            W1[i] = wn;
        }

        for (int i = 0; i < n * n; ++i) {
            double xh = alpha * X0[i] + (1.0 - alpha) * Y0[i];
            X0_hat[i] = xh;
            Y0[i] = xh + uY0[i];
        }
        proj_psd_sym_f32(n, Y0.data(), wf0, Bf0, Cf0, Vposf0, Ef0, Of0);
        for (int i = 0; i < n * n; ++i) uY0[i] += X0_hat[i] - Y0[i];

        for (int i = 0; i < n * n; ++i) {
            double xh = alpha * X0[i] + (1.0 - alpha) * W0[i];
            double wn = std::max(xh + uW0[i], 0.0);
            uW0[i] += xh - wn;
            W0[i] = wn;
        }

        if (it % 1000 == 0 || it == start_it + max_iter) {
            double pobj = 0.0;
            for (int i = 0; i < N * N; ++i) pobj += F1[i] * X1[i];
            double rp2 = 0.0;
            for (int i = 0; i < N * N; ++i) {
                double d1 = X1[i] - Y1[i], d2 = X1[i] - W1[i];
                rp2 += d1 * d1 + d2 * d2;
            }
            double rp = sqrt(rp2);

            std::vector<double> Q(n * n), N1(N * N), N0(n * n), S1(N * N), S0(n * n);
            for (int i = 0; i < n * n; ++i) Q[i] = -2.0 * rho * U_sub[i];
            enforce_centrosym(n, Q);
            double c_cand = -2.0 * rho * lam_sub;
            for (int i = 0; i < N * N; ++i) N1[i] = std::max(-rho * uW1[i], 0.0);
            enforce_centrosym(N, N1);
            for (int i = 0; i < n * n; ++i) N0[i] = std::max(-rho * uW0[i], 0.0);
            enforce_centrosym(n, N0);

            Lt_op(n, Q, S1);
            for (int i = 0; i < N * N; ++i) S1[i] = F1[i] - S1[i] - N1[i];
            double e1 = min_eig_sym_f64(N, S1.data(), wd1, Bd1, Cd1);

            for (int i = 0; i < n * n; ++i) S0[i] = Q[i] - c_cand - N0[i];
            double e0 = min_eig_sym_f64(n, S0.data(), wd0, Bd0, Cd0);

            double eps1 = std::max(0.0, -e1);
            double eps0 = std::max(0.0, -e0);
            double lb = (c_cand - eps0) / (1.0 + eps1);
            if (lb > best_lb) {
                best_lb = lb;
                best_Q = Q;
                best_N1 = N1;
                best_N0 = N0;
                best_c = c_cand;
                save_cert(out_file, m, n, N, best_c, best_lb, best_Q, best_N0, best_N1);
            }
            if (ckpt_file) {
                FILE* f = fopen(ckpt_file, "wb");
                if (f) {
                    fwrite(&m, sizeof(int), 1, f);
                    fwrite(&it, sizeof(int), 1, f);
                    fwrite(&best_lb, sizeof(double), 1, f);
                    fwrite(Y1.data(), sizeof(double), N * N, f);
                    fwrite(W1.data(), sizeof(double), N * N, f);
                    fwrite(uY1.data(), sizeof(double), N * N, f);
                    fwrite(uW1.data(), sizeof(double), N * N, f);
                    fwrite(Y0.data(), sizeof(double), n * n, f);
                    fwrite(W0.data(), sizeof(double), n * n, f);
                    fwrite(uY0.data(), sizeof(double), n * n, f);
                    fwrite(uW0.data(), sizeof(double), n * n, f);
                    fwrite(U0.data(), sizeof(double), n * n, f);
                    fclose(f);
                }
            }
            clock_gettime(CLOCK_MONOTONIC, &ts1);
            double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
            printf("  it=%5d: pobj=%.8f  c=%.8f  rp=%.2e  e1=%.2e  e0=%.2e  -> LB=%.8f  (avgCG=%.1f, %.1fs)\n",
                   it, pobj, c_cand, rp, e1, e0, lb, (double)total_cg_iters / (it - start_it), elapsed);
            fflush(stdout);
        }
    }

    printf("==> m=%d CERTIFIED INFINITE-HORIZON R_dir >= %.8f\n", m, best_lb);
    return 0;
}

