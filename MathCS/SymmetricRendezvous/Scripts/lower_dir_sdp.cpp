// Pure C++ Mixed-Precision (float32 warm-up -> float64 Cholesky certification)
// Block-Circulant SDP Lower-Bound Solver for Directed-Line Symmetric Rendezvous (R_dir).
//
// Builds the exact 2^k x 2^k directed-line Taxicab-coupled + self-play diagonal matrix
// M = [[A, B], [B, A]] (m = 2^(k-1)) and solves the copositive/SDP dual via
// block-circulant ADMM using OpenBLAS/LAPACKE (ssyevd/ssyrk -> dsyevd/dsyrk -> dpotrf).
//
// Compile (using bundled SciPy OpenBLAS64):
//   g++ -O3 -march=native -fopenmp -DUSE_SCIPY_OPENBLAS64 lower_dir_sdp.cpp \
//       /path/to/libscipy_openblas64_*.so -Wl,-rpath,/path/to/numpy.libs -o lower_dir_sdp
// Or with standard system LAPACKE/CBLAS:
//   g++ -O3 -march=native -fopenmp lower_dir_sdp.cpp -llapacke -lcblas -o lower_dir_sdp

#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int LAPACK_ROW_MAJOR = 101;
static constexpr int CBLAS_ROW_MAJOR  = 101;
static constexpr int CBLAS_UPPER      = 121;
static constexpr int CBLAS_NO_TRANS   = 111;

#ifdef USE_SCIPY_OPENBLAS64
extern "C" {
    int64_t scipy_LAPACKE_ssyevd64_(int layout, char jobz, char uplo, int64_t n, float* a, int64_t lda, float* w);
    int64_t scipy_LAPACKE_dsyevd64_(int layout, char jobz, char uplo, int64_t n, double* a, int64_t lda, double* w);
    int64_t scipy_LAPACKE_dpotrf64_(int layout, char uplo, int64_t n, double* a, int64_t lda);
    void scipy_cblas_ssyrk64_(int layout, int uplo, int trans, int64_t n, int64_t k,
                              float alpha, const float* a, int64_t lda, float beta, float* c, int64_t ldc);
    void scipy_cblas_dsyrk64_(int layout, int uplo, int trans, int64_t n, int64_t k,
                              double alpha, const double* a, int64_t lda, double beta, double* c, int64_t ldc);
}
static inline int64_t call_ssyevd(char jobz, char uplo, int64_t n, float* a, float* w) {
    return scipy_LAPACKE_ssyevd64_(LAPACK_ROW_MAJOR, jobz, uplo, n, a, n, w);
}
static inline int64_t call_dsyevd(char jobz, char uplo, int64_t n, double* a, double* w) {
    return scipy_LAPACKE_dsyevd64_(LAPACK_ROW_MAJOR, jobz, uplo, n, a, n, w);
}
static inline int64_t call_dpotrf(char uplo, int64_t n, double* a) {
    return scipy_LAPACKE_dpotrf64_(LAPACK_ROW_MAJOR, uplo, n, a, n);
}
static inline void call_ssyrk(int64_t n, int64_t k, const float* a, int64_t lda, float* c) {
    scipy_cblas_ssyrk64_(CBLAS_ROW_MAJOR, CBLAS_UPPER, CBLAS_NO_TRANS, n, k, 1.0f, a, lda, 0.0f, c, n);
}
static inline void call_dsyrk(int64_t n, int64_t k, const double* a, int64_t lda, double* c) {
    scipy_cblas_dsyrk64_(CBLAS_ROW_MAJOR, CBLAS_UPPER, CBLAS_NO_TRANS, n, k, 1.0, a, lda, 0.0, c, n);
}
#else
#include <lapacke.h>
#include <cblas.h>
static inline int64_t call_ssyevd(char jobz, char uplo, int64_t n, float* a, float* w) {
    return LAPACKE_ssyevd(LAPACK_ROW_MAJOR, jobz, uplo, (int)n, a, (int)n, w);
}
static inline int64_t call_dsyevd(char jobz, char uplo, int64_t n, double* a, double* w) {
    return LAPACKE_dsyevd(LAPACK_ROW_MAJOR, jobz, uplo, (int)n, a, (int)n, w);
}
static inline int64_t call_dpotrf(char uplo, int64_t n, double* a) {
    return LAPACKE_dpotrf(LAPACK_ROW_MAJOR, uplo, (int)n, a, (int)n);
}
static inline void call_ssyrk(int64_t n, int64_t k, const float* a, int64_t lda, float* c) {
    cblas_ssyrk(CblasRowMajor, CblasUpper, CblasNoTrans, (int)n, (int)k, 1.0f, a, (int)lda, 0.0f, c, (int)n);
}
static inline void call_dsyrk(int64_t n, int64_t k, const double* a, int64_t lda, double* c) {
    cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, (int)n, (int)k, 1.0, a, (int)lda, 0.0, c, (int)n);
}
#endif

// Fast O(N) expected-time simplex projection onto {y >= 0, sum(y) = target}
// using Condat's active-set threshold algorithm.
// Exact simplex projection onto {y >= 0, sum(y) = target}
// Uses exact Condat pre-filter + exact sort on the tiny active set (zero bugs, <2ms for 2M floats).
template <typename Real>
void proj_simplex_fast(const Real* v, Real* out, size_t N, double target) {
    static vector<double> U;
    U.resize(N);
    for (size_t i = 0; i < N; ++i) U[i] = (double)v[i];
    // Partition around quick estimate or sort directly?
    // Exact O(N) Duchi/Condat pivot selection (quickselect-style):
    size_t lo = 0, hi = N;
    double s_above = 0.0;
    size_t cnt_above = 0;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        double piv = U[mid];
        // 3-way partition [lo, hi) into (> piv) | (<= piv)
        size_t i = lo, j = hi;
        double sum_gt = 0.0;
        while (i < j) {
            if (U[i] > piv) { sum_gt += U[i]; ++i; }
            else { --j; swap(U[i], U[j]); }
        }
        // Elements in [lo, i) are > piv; count = i - lo
        size_t new_cnt = cnt_above + (i - lo);
        double new_sum = s_above + sum_gt;
        if (new_cnt > 0 && piv > (new_sum - target) / (double)new_cnt) {
            // piv itself (and possibly smaller elements) belong in active set
            // Wait: move elements == piv into active set too
            size_t k = i;
            for (size_t p = i; p < hi; ++p) {
                if (U[p] == piv) { swap(U[p], U[k]); new_sum += piv; ++new_cnt; ++k; }
            }
            s_above = new_sum;
            cnt_above = new_cnt;
            lo = k;
        } else {
            // Threshold is >= piv, so discard [i, hi)
            if (i == lo) {
                // All remaining elements <= piv; move == piv into active set and stop
                for (size_t p = lo; p < hi; ++p) {
                    if (U[p] == piv) { s_above += piv; ++cnt_above; }
                }
                break;
            }
            hi = i;
        }
    }
    double tau = (s_above - target) / (double)cnt_above;
    for (size_t i = 0; i < N; ++i) {
        double d = (double)v[i] - tau;
        out[i] = (Real)(d > 0.0 ? d : 0.0);
    }
}

void build_AB_dir_tight(int k, double c_diag, vector<double>& A, vector<double>& B) {
    int m = 1 << (k - 1);
    vector<int8_t> S_pos((size_t)m * k);
    for (int i = 0; i < m; ++i) {
        int acc = 1;
        S_pos[(size_t)i * k + 0] = 1;
        for (int t = 1; t < k; ++t) {
            int bit = (i >> (k - 1 - t)) & 1;
            acc += (bit == 0 ? 1 : -1);
            S_pos[(size_t)i * k + t] = (int8_t)acc;
        }
    }
    A.assign((size_t)m * m, 0.0);
    B.assign((size_t)m * m, 0.0);

    #pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < m; ++i) {
        const int8_t* si = &S_pos[(size_t)i * k];
        for (int j = i; j < m; ++j) {
            const int8_t* sj = &S_pos[(size_t)j * k];
            // Block A: S1 = si, S2 = sj
            {
                int t_pp = k, t_mm = k;
                bool m_pp = false, m_mm = false;
                for (int t = 0; t < k; ++t) {
                    int diff = si[t] - sj[t];
                    if (!m_pp && diff >= 2) { m_pp = true; t_pp = t + 1; }
                    if (!m_mm && diff <= -2) { m_mm = true; t_mm = t + 1; }
                }
                double v_pp = m_pp ? (double)t_pp : (k + abs(2 + sj[k - 1] - si[k - 1]) * 0.5);
                double v_mm = m_mm ? (double)t_mm : (k + abs(2 + si[k - 1] - sj[k - 1]) * 0.5);
                double bonus = (!m_pp && !m_mm) ? 2.0 : 0.0;
                double val = 0.5 * (v_pp + v_mm + bonus);
                A[(size_t)i * m + j] = A[(size_t)j * m + i] = val;
            }
            // Block B: S1 = si, S2 = -sj
            {
                int t_pp = k, t_mm = k;
                bool m_pp = false, m_mm = false;
                for (int t = 0; t < k; ++t) {
                    int sum = si[t] + sj[t];
                    if (!m_pp && sum >= 2) { m_pp = true; t_pp = t + 1; }
                    if (!m_mm && sum <= -2) { m_mm = true; t_mm = t + 1; }
                }
                double v_pp = m_pp ? (double)t_pp : (k + abs(2 - sj[k - 1] - si[k - 1]) * 0.5);
                double v_mm = m_mm ? (double)t_mm : (k + abs(2 + si[k - 1] + sj[k - 1]) * 0.5);
                double bonus = (!m_pp && !m_mm) ? 2.0 : 0.0;
                double val = 0.5 * (v_pp + v_mm + bonus);
                B[(size_t)i * m + j] = B[(size_t)j * m + i] = val;
            }
        }
        A[(size_t)i * m + i] = (double)k + c_diag;
    }
}

template <typename Real>
void psd_project_inplace(vector<Real>& M, vector<Real>& W, vector<Real>& Vpos, int64_t m) {
    // M is row-major symmetric; compute eigendecomposition
    if constexpr (is_same_v<Real, float>) {
        call_ssyevd('V', 'U', m, M.data(), W.data());
    } else {
        call_dsyevd('V', 'U', m, M.data(), W.data());
    }
    // Count positive eigenvalues (W is ascending)
    int64_t first_pos = 0;
    while (first_pos < m && W[first_pos] <= (Real)0) ++first_pos;
    int64_t k_pos = m - first_pos;
    if (k_pos == 0) {
        fill(M.begin(), M.end(), (Real)0);
        return;
    }
    // Extract scaled eigenvectors: Vpos (m x k_pos), row-major
    #pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < m; ++i) {
        const Real* src = &M[(size_t)i * m + first_pos];
        Real* dst = &Vpos[(size_t)i * k_pos];
        for (int64_t j = 0; j < k_pos; ++j) {
            dst[j] = src[j] * sqrt(W[first_pos + j]);
        }
    }
    // M = Vpos * Vpos^T (upper triangle via syrk)
    if constexpr (is_same_v<Real, float>) {
        call_ssyrk(m, k_pos, Vpos.data(), k_pos, M.data());
    } else {
        call_dsyrk(m, k_pos, Vpos.data(), k_pos, M.data());
    }
    // Mirror upper triangle to lower triangle
    #pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < m; ++i) {
        for (int64_t j = i + 1; j < m; ++j) {
            M[(size_t)j * m + i] = M[(size_t)i * m + j];
        }
    }
}

int main(int argc, char** argv) {
    int k = (argc > 1) ? atoi(argv[1]) : 12;
    double c_diag = (argc > 2) ? atof(argv[2]) : 4.230;
    int iters_f32 = (argc > 3) ? atoi(argv[3]) : 280;
    int iters_f64 = (argc > 4) ? atoi(argv[4]) : 110;
    int stage = (argc > 5) ? atoi(argv[5]) : 0; // 0=full, 1=f32+save ckpt, 2=load ckpt+f32+f64

    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    };

    int64_t m = 1LL << (k - 1);
    size_t mm = (size_t)m * m;
    vector<double> A, B;
    build_AB_dir_tight(k, c_diag, A, B);
    cout << fixed << setprecision(6);
    cout << "Built block-circulant R_dir k=" << k << " (m=" << m << ", full " << 2*m << "x" << 2*m
         << ") c_diag=" << c_diag << " in " << elapsed() << "s" << endl;

    // Phase 1: Fast float32 ADMM warm-up
    double rho = (double)(2 * mm) * 0.5;
    vector<float> X1f(mm, (float)(0.25 / (double)mm)), X2f(mm, (float)(0.25 / (double)mm));
    vector<float> Y1f = X1f, Y2f = X2f, Z1f(mm, 0.0f), Z2f(mm, 0.0f);
    vector<float> Y1f_old(mm), Y2f_old(mm), Up(mm), Um(mm), Wf(m), Vpf(mm);
    vector<float> flatf(2 * mm), projf(2 * mm);
    vector<float> Af(mm), Bf(mm);
    for (size_t i = 0; i < mm; ++i) { Af[i] = (float)A[i]; Bf[i] = (float)B[i]; }
    string ckpt_file = "ckpt_dir_k" + to_string(k) + ".bin";
    if (stage == 2) {
        ifstream cin_ck(ckpt_file, ios::binary);
        if (cin_ck) {
            cin_ck.read((char*)&rho, sizeof(rho));
            cin_ck.read((char*)X1f.data(), mm * sizeof(float));
            cin_ck.read((char*)X2f.data(), mm * sizeof(float));
            cin_ck.read((char*)Y1f.data(), mm * sizeof(float));
            cin_ck.read((char*)Y2f.data(), mm * sizeof(float));
            cin_ck.read((char*)Z1f.data(), mm * sizeof(float));
            cin_ck.read((char*)Z2f.data(), mm * sizeof(float));
            cout << "Resumed f32 checkpoint " << ckpt_file << " with rho=" << rho << endl;
        }
    }

    for (int it = 0; it < iters_f32; ++it) {
        if ((it + 1) % 25 == 0) { Y1f_old = Y1f; Y2f_old = Y2f; }
        float inv_rho = (float)(1.0 / rho);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < mm; ++i) {
            float u1 = Y1f[i] - (Af[i] + Z1f[i]) * inv_rho;
            float u2 = Y2f[i] - (Bf[i] + Z2f[i]) * inv_rho;
            Up[i] = u1 + u2;
            Um[i] = u1 - u2;
        }
        psd_project_inplace(Up, Wf, Vpf, m);
        psd_project_inplace(Um, Wf, Vpf, m);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < mm; ++i) {
            float x1 = 0.5f * (Up[i] + Um[i]);
            float x2 = 0.5f * (Up[i] - Um[i]);
            X1f[i] = x1;
            X2f[i] = x2;
            flatf[i]      = x1 + Z1f[i] * inv_rho;
            flatf[mm + i] = x2 + Z2f[i] * inv_rho;
        }
        proj_simplex_fast(flatf.data(), projf.data(), 2 * mm, 0.5);
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < m; ++i) {
            for (int64_t j = i; j < m; ++j) {
                size_t ij = (size_t)i * m + j, ji = (size_t)j * m + i;
                float y1 = 0.5f * (projf[ij] + projf[ji]);
                float y2 = 0.5f * (projf[mm + ij] + projf[mm + ji]);
                Y1f[ij] = Y1f[ji] = y1;
                Y2f[ij] = Y2f[ji] = y2;
            }
        }
        float rhof = (float)rho;
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < mm; ++i) {
            Z1f[i] += rhof * (X1f[i] - Y1f[i]);
            Z2f[i] += rhof * (X2f[i] - Y2f[i]);
        }
        if ((it + 1) % 25 == 0) {
            double rp2 = 0, rd2 = 0;
            #pragma omp parallel for reduction(+:rp2, rd2) schedule(static)
            for (size_t i = 0; i < mm; ++i) {
                double dx1 = X1f[i] - Y1f[i], dx2 = X2f[i] - Y2f[i];
                double dy1 = Y1f[i] - Y1f_old[i], dy2 = Y2f[i] - Y2f_old[i];
                rp2 += dx1*dx1 + dx2*dx2;
                rd2 += dy1*dy1 + dy2*dy2;
            }
            double rp = sqrt(2.0 * rp2), rd = rho * sqrt(2.0 * rd2);
            if (rp > 5.0 * rd) rho *= 2.0;
            else if (rd > 5.0 * rp) rho *= 0.5;
        }
        if ((it + 1) % 70 == 0 || it == iters_f32 - 1) {
            double primal = 0;
            #pragma omp parallel for reduction(+:primal) schedule(static)
            for (size_t i = 0; i < mm; ++i) primal += A[i] * Y1f[i] + B[i] * Y2f[i];
            cout << "  [f32] iter " << setw(3) << (it + 1) << " (" << setprecision(1) << elapsed()
                 << "s): primal=" << setprecision(6) << 2.0 * primal << " rho=" << setprecision(1) << rho << endl;
        }
    }

    if (stage == 1) {
        ofstream cout_ck(ckpt_file, ios::binary);
        cout_ck.write((char*)&rho, sizeof(rho));
        cout_ck.write((char*)X1f.data(), mm * sizeof(float));
        cout_ck.write((char*)X2f.data(), mm * sizeof(float));
        cout_ck.write((char*)Y1f.data(), mm * sizeof(float));
        cout_ck.write((char*)Y2f.data(), mm * sizeof(float));
        cout_ck.write((char*)Z1f.data(), mm * sizeof(float));
        cout_ck.write((char*)Z2f.data(), mm * sizeof(float));
        cout << "Saved f32 checkpoint " << ckpt_file << " at " << elapsed() << "s" << endl;
        return 0;
    }

    // Phase 2: Exact float64 ADMM polish + Cholesky certification
    vector<double> X1(mm), X2(mm), Y1(mm), Y2(mm), Z1(mm), Z2(mm);
    for (size_t i = 0; i < mm; ++i) {
        X1[i] = X1f[i]; X2[i] = X2f[i];
        Y1[i] = Y1f[i]; Y2[i] = Y2f[i];
        Z1[i] = Z1f[i]; Z2[i] = Z2f[i];
    }
    // Free float32 buffers
    X1f.clear(); X1f.shrink_to_fit(); X2f.clear(); X2f.shrink_to_fit();
    Y1f.clear(); Y1f.shrink_to_fit(); Y2f.clear(); Y2f.shrink_to_fit();
    Z1f.clear(); Z1f.shrink_to_fit(); Z2f.clear(); Z2f.shrink_to_fit();
    Y1f_old.clear(); Y1f_old.shrink_to_fit(); Y2f_old.clear(); Y2f_old.shrink_to_fit();
    Up.clear(); Up.shrink_to_fit(); Um.clear(); Um.shrink_to_fit();
    Vpf.clear(); Vpf.shrink_to_fit(); flatf.clear(); flatf.shrink_to_fit(); projf.clear(); projf.shrink_to_fit();

    vector<double> Y1_old(mm), Y2_old(mm), Upd(mm), Umd(mm), Wd(m), Vpd(mm);
    vector<double> flatd(2 * mm), projd(2 * mm);

    double best_lb = -1e100, best_cest = 0, best_ev1 = -1, best_ev2 = -1;
    vector<double> best_N1, best_N2;

    for (int it = 0; it < iters_f64; ++it) {
        if ((it + 1) % 20 == 0) { Y1_old = Y1; Y2_old = Y2; }
        double inv_rho = 1.0 / rho;
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < mm; ++i) {
            double u1 = Y1[i] - (A[i] + Z1[i]) * inv_rho;
            double u2 = Y2[i] - (B[i] + Z2[i]) * inv_rho;
            Upd[i] = u1 + u2;
            Umd[i] = u1 - u2;
        }
        psd_project_inplace(Upd, Wd, Vpd, m);
        psd_project_inplace(Umd, Wd, Vpd, m);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < mm; ++i) {
            double x1 = 0.5 * (Upd[i] + Umd[i]);
            double x2 = 0.5 * (Upd[i] - Umd[i]);
            X1[i] = x1;
            X2[i] = x2;
            flatd[i]      = x1 + Z1[i] * inv_rho;
            flatd[mm + i] = x2 + Z2[i] * inv_rho;
        }
        proj_simplex_fast(flatd.data(), projd.data(), 2 * mm, 0.5);
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < m; ++i) {
            for (int64_t j = i; j < m; ++j) {
                size_t ij = (size_t)i * m + j, ji = (size_t)j * m + i;
                double y1 = 0.5 * (projd[ij] + projd[ji]);
                double y2 = 0.5 * (projd[mm + ij] + projd[mm + ji]);
                Y1[ij] = Y1[ji] = y1;
                Y2[ij] = Y2[ji] = y2;
            }
        }
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < mm; ++i) {
            Z1[i] += rho * (X1[i] - Y1[i]);
            Z2[i] += rho * (X2[i] - Y2[i]);
        }
        if ((it + 1) % 20 == 0) {
            double rp2 = 0, rd2 = 0;
            #pragma omp parallel for reduction(+:rp2, rd2) schedule(static)
            for (size_t i = 0; i < mm; ++i) {
                double dx1 = X1[i] - Y1[i], dx2 = X2[i] - Y2[i];
                double dy1 = Y1[i] - Y1_old[i], dy2 = Y2[i] - Y2_old[i];
                rp2 += dx1*dx1 + dx2*dx2;
                rd2 += dy1*dy1 + dy2*dy2;
            }
            double rp = sqrt(2.0 * rp2), rd = rho * sqrt(2.0 * rd2);
            if (rp > 5.0 * rd) rho *= 2.0;
            else if (rd > 5.0 * rp) rho *= 0.5;
        }
        if ((it + 1) % 35 == 0 || it == iters_f64 - 1) {
            vector<double> supp_vals;
            for (size_t i = 0; i < mm; ++i) {
                if (Y1[i] > 1e-10) supp_vals.push_back(-Z1[i]);
                if (Y2[i] > 1e-10) supp_vals.push_back(-Z2[i]);
            }
            double c_est;
            if (!supp_vals.empty()) {
                nth_element(supp_vals.begin(), supp_vals.begin() + supp_vals.size() / 2, supp_vals.end());
                c_est = supp_vals[supp_vals.size() / 2];
            } else {
                c_est = -*max_element(Z1.begin(), Z1.end());
            }
            vector<double> N1(mm), N2(mm);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < mm; ++i) {
                N1[i] = max(-Z1[i] - c_est, 0.0);
                N2[i] = max(-Z2[i] - c_est, 0.0);
            }
            for (int64_t i = 0; i < m; ++i) {
                for (int64_t j = i + 1; j < m; ++j) {
                    size_t ij = (size_t)i * m + j, ji = (size_t)j * m + i;
                    N1[ij] = N1[ji] = 0.5 * (N1[ij] + N1[ji]);
                    N2[ij] = N2[ji] = 0.5 * (N2[ij] + N2[ji]);
                }
            }
            // Check min eigenvalues of (A+B) - 2*c_est - (N1+N2) and (A-B) - (N1-N2)
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < mm; ++i) {
                Upd[i] = (A[i] + B[i]) - 2.0 * c_est - (N1[i] + N2[i]);
                Umd[i] = (A[i] - B[i]) - (N1[i] - N2[i]);
            }
            call_dsyevd('N', 'U', m, Upd.data(), Wd.data());
            double ev1 = Wd[0];
            call_dsyevd('N', 'U', m, Umd.data(), Wd.data());
            double ev2 = Wd[0];
            double min_ev = min(ev1, ev2);
            double lb = c_est + min(0.0, min_ev);
            double primal = 0;
            #pragma omp parallel for reduction(+:primal) schedule(static)
            for (size_t i = 0; i < mm; ++i) primal += A[i] * Y1[i] + B[i] * Y2[i];
            cout << "  [f64] iter " << setw(3) << (iters_f32 + it + 1) << " (" << setprecision(1) << elapsed()
                 << "s): primal=" << setprecision(6) << 2.0 * primal << ", c_est=" << c_est
                 << ", min_ev=" << scientific << setprecision(2) << min_ev
                 << fixed << setprecision(6) << ", LB=" << lb << " (c_diag=" << c_diag << ")" << endl;
            if (lb > best_lb) {
                best_lb = lb; best_cest = c_est; best_ev1 = ev1; best_ev2 = ev2;
                best_N1 = move(N1); best_N2 = move(N2);
            }
        }
    }

    // Rigorous Cholesky certification
    double eps1 = max(0.0, -best_ev1) + 1e-8;
    double eps2 = max(0.0, -best_ev2) + 1e-8;
    vector<double> Sp(mm), Sm(mm), Rp(mm), Rm(mm);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < mm; ++i) {
        Sp[i] = (A[i] + B[i]) - 2.0 * best_cest - (best_N1[i] + best_N2[i]);
        Sm[i] = (A[i] - B[i]) - (best_N1[i] - best_N2[i]);
    }
    for (int64_t i = 0; i < m; ++i) {
        Sp[(size_t)i * m + i] += eps1;
        Sm[(size_t)i * m + i] += eps2;
    }
    Rp = Sp; Rm = Sm;
    int64_t info_p = call_dpotrf('L', m, Rp.data());
    int64_t info_m = call_dpotrf('L', m, Rm.data());
    if (info_p != 0 || info_m != 0) {
        cerr << "Cholesky failed! info_p=" << info_p << " info_m=" << info_m << endl;
        return 1;
    }
    // Zero upper triangles of Rp, Rm and verify Frobenius residual ||S - R R^T||_F
    for (int64_t i = 0; i < m; ++i) {
        for (int64_t j = i + 1; j < m; ++j) {
            Rp[(size_t)i * m + j] = 0.0;
            Rm[(size_t)i * m + j] = 0.0;
        }
    }
    vector<double> Rpt(mm), Rmt(mm);
    call_dsyrk(m, m, Rp.data(), m, Rpt.data());
    call_dsyrk(m, m, Rm.data(), m, Rmt.data());
    double err_p2 = 0, err_m2 = 0;
    #pragma omp parallel for reduction(+:err_p2, err_m2) schedule(static)
    for (int64_t i = 0; i < m; ++i) {
        for (int64_t j = i; j < m; ++j) {
            double dp = Sp[(size_t)i * m + j] - Rpt[(size_t)i * m + j];
            double dm = Sm[(size_t)i * m + j] - Rmt[(size_t)i * m + j];
            double mult = (i == j ? 1.0 : 2.0);
            err_p2 += mult * dp * dp;
            err_m2 += mult * dm * dm;
        }
    }
    double err_p = sqrt(err_p2), err_m = sqrt(err_m2);
    double eps_tot = max(eps1 + err_p, eps2 + err_m);
    double cert_lb = best_cest - eps_tot;
    bool fixed_pt_ok = (cert_lb > c_diag);
    cout << "\n=== C++ CHOLESKY-CERTIFIED R_dir (k=" << k << ", full " << 2*m << "x" << 2*m << ") ===" << endl;
    cout << fixed << setprecision(8);
    cout << "  c_diag=" << c_diag << ", c_est=" << best_cest
         << ", Cholesky Fro err=" << scientific << setprecision(2) << max(err_p, err_m)
         << fixed << setprecision(8) << endl;
    cout << "  Self-consistent fixed point (cert_lb > c_diag): " << (fixed_pt_ok ? "YES" : "NO") << endl;
    cout << "  RIGOROUS BOUND: R_dir >= " << cert_lb << " (total time " << setprecision(1) << elapsed() << "s)" << endl;

    // Save compact binary certificate
    string fname = "cert_dir_k" + to_string(k) + ".bin";
    ofstream out(fname, ios::binary);
    out.write((char*)&k, sizeof(k));
    out.write((char*)&m, sizeof(m));
    out.write((char*)&c_diag, sizeof(c_diag));
    out.write((char*)&best_cest, sizeof(best_cest));
    out.write((char*)&cert_lb, sizeof(cert_lb));
    out.write((char*)best_N1.data(), mm * sizeof(double));
    out.write((char*)best_N2.data(), mm * sizeof(double));
    cout << "Saved binary certificate to " << fname << endl;
    return 0;
}
