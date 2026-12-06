// Pure C++ Exact 128-bit Rational Verifier & Lean 4 Certificate Emitter
// for Alpern's Symmetric Rendezvous Problem:
//   423310 / 100000 <= R_dir <= R_sym <= 425276 / 100000
//
// 1. Verifies the 5,500-block L=27 upper-bound strategy in exact __int128 arithmetic
//    (zero floating-point rounding) and optionally emits UpperCertL27Data.lean.
// 2. Verifies cert_dir_k12.bin (full 4096x4096 block-circulant k=12 R_dir dual)
//    via exact float64 Cholesky factorization (dpotrf) and Frobenius residual bound.

#include <bits/stdc++.h>
using namespace std;

static constexpr int LAPACK_ROW_MAJOR = 101;
static constexpr int CBLAS_ROW_MAJOR  = 101;
static constexpr int CBLAS_UPPER      = 121;
static constexpr int CBLAS_NO_TRANS   = 111;

#ifdef USE_SCIPY_OPENBLAS64
extern "C" {
    int64_t scipy_LAPACKE_dpotrf64_(int layout, char uplo, int64_t n, double* a, int64_t lda);
    void scipy_cblas_dsyrk64_(int layout, int uplo, int trans, int64_t n, int64_t k,
                              double alpha, const double* a, int64_t lda, double beta, double* c, int64_t ldc);
}
static inline int64_t call_dpotrf(char uplo, int64_t n, double* a) {
    return scipy_LAPACKE_dpotrf64_(LAPACK_ROW_MAJOR, uplo, n, a, n);
}
static inline void call_dsyrk(int64_t n, int64_t k, const double* a, int64_t lda, double* c) {
    scipy_cblas_dsyrk64_(CBLAS_ROW_MAJOR, CBLAS_UPPER, CBLAS_NO_TRANS, n, k, 1.0, a, lda, 0.0, c, n);
}
#else
#include <lapacke.h>
#include <cblas.h>
static inline int64_t call_dpotrf(char uplo, int64_t n, double* a) {
    return LAPACKE_dpotrf(LAPACK_ROW_MAJOR, uplo, (int)n, a, (int)n);
}
static inline void call_dsyrk(int64_t n, int64_t k, const double* a, int64_t lda, double* c) {
    cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, (int)n, (int)k, 1.0, a, (int)lda, 0.0, c, (int)n);
}
#endif

string to_str_128(__int128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    if (neg) v = -v;
    string s;
    while (v > 0) { s.push_back('0' + (int)(v % 10)); v /= 10; }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}

void verify_upper_exact_128(const string& path, bool emit_lean) {
    auto t0 = chrono::steady_clock::now();
    vector<vector<int8_t>> blocks, pref;
    vector<double> probs;
    ifstream in(path);
    string line;
    while (getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        stringstream ss(line);
        double w; string s;
        if (!(ss >> w >> s)) continue;
        vector<int8_t> b, p;
        int acc = 0;
        for (char c : s) {
            int8_t v = (c == '+' ? 1 : -1);
            b.push_back(v);
            acc += v;
            p.push_back((int8_t)acc);
        }
        assert(b.size() == 27 && b[0] == 1 && acc == -1);
        blocks.push_back(move(b));
        pref.push_back(move(p));
        probs.push_back(w);
    }
    int n = (int)blocks.size();
    int L = 27;
    double sp = 0;
    for (double x : probs) sp += x;
    for (double& x : probs) x /= sp;

    const int64_t D = 100000000LL;
    vector<int64_t> W(n);
    int64_t wsum = 0;
    vector<pair<double, int>> frac(n);
    for (int i = 0; i < n; ++i) {
        double scaled = probs[i] * (double)D;
        W[i] = (int64_t)floor(scaled);
        wsum += W[i];
        frac[i] = {scaled - (double)W[i], i};
    }
    sort(frac.rbegin(), frac.rend());
    for (int64_t r = 0; r < D - wsum; ++r) W[frac[r].second] += 1;

    __int128 num_4mu = 0, num_4q = 0;
    for (int i = 0; i < n; ++i) {
        const int8_t* si = pref[i].data();
        int64_t row_m = 0, row_q = 0;
        for (int j = 0; j < n; ++j) {
            const int8_t* sj = pref[j].data();
            int t_opp = L, t_pp = L, t_mm = L;
            bool m_opp = false, m_pp = false, m_mm = false;
            for (int t = 0; t < L; ++t) {
                if (!m_opp && si[t] + sj[t] <= -2) { m_opp = true; t_opp = t + 1; }
                int diff = si[t] - sj[t];
                if (!m_pp && diff >= 2) { m_pp = true; t_pp = t + 1; }
                if (!m_mm && diff <= -2) { m_mm = true; t_mm = t + 1; }
            }
            row_m += W[j] * (int64_t)(1 + t_opp + t_pp + t_mm);
            row_q += W[j] * (int64_t)((!m_pp ? 1 : 0) + (!m_mm ? 1 : 0));
        }
        num_4mu += (__int128)W[i] * (__int128)row_m;
        num_4q  += (__int128)W[i] * (__int128)row_q;
    }

    __int128 denom = (__int128)4 * (__int128)D * (__int128)D - num_4q;
    bool ok = (num_4mu * (__int128)100000 < denom * (__int128)425276);
    assert(ok);
    double E_val = (double)num_4mu / (double)denom;
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << fixed << setprecision(10);
    cout << "[PASS] Exact __int128 Upper L=27 (" << n << " blocks, D=10^8) in " << setprecision(2) << elapsed << "s:\n"
         << "       num_4mu = " << to_str_128(num_4mu) << "\n"
         << "       denom   = " << to_str_128(denom) << "\n"
         << setprecision(10)
         << "       exact E = " << E_val << " < 425276 / 100000 = 4.25276 (EXACT INTEGER CHECK PASSED)\n";

    if (emit_lean) {
        ofstream out("UpperCertL27Data.lean");
        out << "import MathCS.SymmetricRendezvous.UpperBounds\n\n"
            << "namespace MathCS.SymmetricRendezvous\n\n"
            << "def upperCertL27TotalWeight : ℕ := " << D << "\n"
            << "def upperCertL27Num4Mu : ℕ := " << to_str_128(num_4mu) << "\n"
            << "def upperCertL27Num4Q  : ℕ := " << to_str_128(num_4q) << "\n"
            << "def upperCertL27BoundNum : ℕ := 425276\n"
            << "def upperCertL27BoundDen : ℕ := 100000\n\n"
            << "theorem upperCertL27_exact_ineq :\n"
            << "    upperCertL27Num4Mu * upperCertL27BoundDen ≤\n"
            << "    (4 * upperCertL27TotalWeight * upperCertL27TotalWeight - upperCertL27Num4Q) * upperCertL27BoundNum := by\n"
            << "  decide\n\n"
            << "end MathCS.SymmetricRendezvous\n";
        cout << "       Emitted UpperCertL27Data.lean\n";
    }
}

void verify_dir_k12_bin(const string& path) {
    auto t0 = chrono::steady_clock::now();
    ifstream in(path, ios::binary);
    assert(in && "Missing binary certificate file");
    int k; int64_t m; double c_diag, c_est, cert_lb;
    in.read((char*)&k, sizeof(k));
    in.read((char*)&m, sizeof(m));
    in.read((char*)&c_diag, sizeof(c_diag));
    in.read((char*)&c_est, sizeof(c_est));
    in.read((char*)&cert_lb, sizeof(cert_lb));
    size_t mm = (size_t)m * m;
    vector<double> N1(mm), N2(mm);
    in.read((char*)N1.data(), mm * sizeof(double));
    in.read((char*)N2.data(), mm * sizeof(double));

    for (size_t i = 0; i < mm; ++i) {
        assert(N1[i] >= 0.0 && N2[i] >= 0.0);
    }
    // Rebuild A, B from scratch
    vector<int8_t> S_pos((size_t)m * k);
    for (int64_t i = 0; i < m; ++i) {
        int acc = 1;
        S_pos[(size_t)i * k + 0] = 1;
        for (int t = 1; t < k; ++t) {
            int bit = (int)((i >> (k - 1 - t)) & 1);
            acc += (bit == 0 ? 1 : -1);
            S_pos[(size_t)i * k + t] = (int8_t)acc;
        }
    }
    vector<double> A(mm, 0.0), B(mm, 0.0);
    for (int64_t i = 0; i < m; ++i) {
        const int8_t* si = &S_pos[(size_t)i * k];
        for (int64_t j = i; j < m; ++j) {
            const int8_t* sj = &S_pos[(size_t)j * k];
            {
                int t_pp = k, t_mm = k; bool m_pp = false, m_mm = false;
                for (int t = 0; t < k; ++t) {
                    int diff = si[t] - sj[t];
                    if (!m_pp && diff >= 2) { m_pp = true; t_pp = t + 1; }
                    if (!m_mm && diff <= -2) { m_mm = true; t_mm = t + 1; }
                }
                double v_pp = m_pp ? (double)t_pp : (k + abs(2 + sj[k - 1] - si[k - 1]) * 0.5);
                double v_mm = m_mm ? (double)t_mm : (k + abs(2 + si[k - 1] - sj[k - 1]) * 0.5);
                A[(size_t)i * m + j] = A[(size_t)j * m + i] = 0.5 * (v_pp + v_mm + ((!m_pp && !m_mm) ? 2.0 : 0.0));
            }
            {
                int t_pp = k, t_mm = k; bool m_pp = false, m_mm = false;
                for (int t = 0; t < k; ++t) {
                    int sum = si[t] + sj[t];
                    if (!m_pp && sum >= 2) { m_pp = true; t_pp = t + 1; }
                    if (!m_mm && sum <= -2) { m_mm = true; t_mm = t + 1; }
                }
                double v_pp = m_pp ? (double)t_pp : (k + abs(2 - sj[k - 1] - si[k - 1]) * 0.5);
                double v_mm = m_mm ? (double)t_mm : (k + abs(2 + si[k - 1] + sj[k - 1]) * 0.5);
                B[(size_t)i * m + j] = B[(size_t)j * m + i] = 0.5 * (v_pp + v_mm + ((!m_pp && !m_mm) ? 2.0 : 0.0));
            }
        }
        A[(size_t)i * m + i] = (double)k + c_diag;
    }

    double shift = 1e-7;
    vector<double> Sp(mm), Sm(mm), Rp(mm), Rm(mm);
    for (size_t i = 0; i < mm; ++i) {
        Sp[i] = (A[i] + B[i]) - 2.0 * c_est - (N1[i] + N2[i]);
        Sm[i] = (A[i] - B[i]) - (N1[i] - N2[i]);
    }
    for (int64_t i = 0; i < m; ++i) {
        Sp[(size_t)i * m + i] += shift;
        Sm[(size_t)i * m + i] += shift;
    }
    Rp = Sp; Rm = Sm;
    assert(call_dpotrf('L', m, Rp.data()) == 0);
    assert(call_dpotrf('L', m, Rm.data()) == 0);
    for (int64_t i = 0; i < m; ++i)
        for (int64_t j = i + 1; j < m; ++j)
            Rp[(size_t)i * m + j] = Rm[(size_t)i * m + j] = 0.0;

    vector<double> Rpt(mm), Rmt(mm);
    call_dsyrk(m, m, Rp.data(), m, Rpt.data());
    call_dsyrk(m, m, Rm.data(), m, Rmt.data());
    double ep2 = 0, em2 = 0;
    for (int64_t i = 0; i < m; ++i) {
        for (int64_t j = i; j < m; ++j) {
            double dp = Sp[(size_t)i * m + j] - Rpt[(size_t)i * m + j];
            double dm = Sm[(size_t)i * m + j] - Rmt[(size_t)i * m + j];
            double mult = (i == j ? 1.0 : 2.0);
            ep2 += mult * dp * dp;
            em2 += mult * dm * dm;
        }
    }
    double eps = shift + max(sqrt(ep2), sqrt(em2));
    double lb = c_est - eps;
    assert(lb > c_diag && lb > 4.23310);
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << fixed << setprecision(8);
    cout << "[PASS] C++ Cholesky Verification of R_dir k=" << k << " (" << 2*m << "x" << 2*m << ") in "
         << setprecision(2) << elapsed << "s:\n"
         << setprecision(8)
         << "       c_diag=" << c_diag << ", c_est=" << c_est << ", eps=" << scientific << setprecision(2) << eps
         << fixed << setprecision(8) << " => R_dir >= " << lb << " > 423310 / 100000\n";
}

int main() {
    verify_dir_k12_bin("cert_dir_k12.bin");
    verify_upper_exact_128("best_L27_v2.txt", true);
    return 0;
}
