// Standalone Exact __int128 Integer-Arithmetic Verifier for m-Step Bellman SDP Certificates
// Zero external BLAS/LAPACK dependencies: uses untrusted double-precision Cholesky as an oracle,
// then verifies every matrix entry in exact 128-bit integer arithmetic (__int128_t).
//
// Verifies the full-matrix Gershgorin exact integer lower bound (D = 10^9) matching
// BellmanMatrixCert (proves R_dir >= 4.250103483545 > 17/4 on cert_m8_f64_40k.bin).
// For the tighter centrosymmetric entrywise copositive no-N bound (D = 10^8,
// 85002364751836433 / 20000059290125880 ≈ 4.250105638127 > 4.25010489 > 17/4) verified
// inside the Lean 4 kernel, see Scripts/emit_lean_certs.py.
//
// Compile & run:
//   g++ -O3 -std=c++17 -o /tmp/verify_bellman_disproof \
//     MathCS/SymmetricRendezvous/Scripts/verify_bellman_disproof.cpp -lm
//   /tmp/verify_bellman_disproof MathCS/SymmetricRendezvous/Certificates/cert_m8_f64_40k.bin [eps0_i eps1_i]

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using i128 = __int128_t;

static void print_i128(i128 x) {
    if (x == 0) { putchar('0'); return; }
    if (x < 0) { putchar('-'); x = -x; }
    char buf[64];
    int p = 0;
    while (x > 0) { buf[p++] = '0' + (int)(x % 10); x /= 10; }
    while (p--) putchar(buf[p]);
}

// Untrusted double-precision lower-triangular Cholesky decomposition (A = L L^T in place).
// Returns 0 on success, or 1-based failing pivot index.
static int cholesky_lower_f64(int n, std::vector<double>& a) {
    for (int i = 0; i < n; ++i) {
        double* row_i = a.data() + (size_t)i * n;
        for (int j = 0; j < i; ++j) {
            const double* row_j = a.data() + (size_t)j * n;
            double sum = row_i[j];
            for (int k = 0; k < j; ++k) sum -= row_i[k] * row_j[k];
            row_i[j] = sum / row_j[j];
        }
        double diag = row_i[i];
        for (int k = 0; k < i; ++k) diag -= row_i[k] * row_i[k];
        if (!(diag > 0.0)) return i + 1;
        row_i[i] = std::sqrt(diag);
        for (int j = i + 1; j < n; ++j) row_i[j] = 0.0;
    }
    return 0;
}

static i128 exact_gershgorin_i128(int sz, const std::vector<int64_t>& S_shift,
                                  const std::vector<double>& L_f, int64_t D) {
    std::vector<int64_t> L_int((size_t)sz * sz, 0);
    for (int i = 0; i < sz; ++i)
        for (int j = 0; j <= i; ++j)
            L_int[(size_t)i * sz + j] = llround(L_f[(size_t)i * sz + j] * (double)D);

    i128 max_row = 0;
    for (int i = 0; i < sz; ++i) {
        i128 row_sum = 0;
        const int64_t* Li = L_int.data() + (size_t)i * sz;
        for (int j = 0; j < sz; ++j) {
            const int64_t* Lj = L_int.data() + (size_t)j * sz;
            int kmax = std::min(i, j);
            i128 gij = 0;
            for (int k = 0; k <= kmax; ++k) gij += (i128)Li[k] * (i128)Lj[k];
            i128 diff = (i128)S_shift[(size_t)i * sz + j] * (i128)D - gij;
            if (diff < 0) diff = -diff;
            row_sum += diff;
        }
        if (row_sum > max_row) max_row = row_sum;
    }
    return max_row;
}

int main(int argc, char** argv) {
    const char* fname = (argc > 1)
        ? argv[1]
        : "MathCS/SymmetricRendezvous/Certificates/cert_m8_f64_40k.bin";
    const int64_t eps0_i = (argc > 2) ? std::atoll(argv[2]) : 250LL;   // 2.5e-7 * 10^9
    const int64_t eps1_i = (argc > 3) ? std::atoll(argv[3]) : 3200LL;  // 3.2e-6 * 10^9

    FILE* f = fopen(fname, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", fname); return 1; }

    int m = 0;
    double c_raw = 0.0, lb_raw = 0.0;
    if (fread(&m, sizeof(int), 1, f) != 1 ||
        fread(&c_raw, sizeof(double), 1, f) != 1 ||
        fread(&lb_raw, sizeof(double), 1, f) != 1) {
        fprintf(stderr, "Read error in header\n"); fclose(f); return 1;
    }
    int n = 1 << m;
    int N = 2 * n;
    std::vector<double> Q((size_t)n * n), N0((size_t)n * n), N1((size_t)N * N);
    if (fread(Q.data(), sizeof(double), (size_t)n * n, f) != (size_t)n * n ||
        fread(N0.data(), sizeof(double), (size_t)n * n, f) != (size_t)n * n ||
        fread(N1.data(), sizeof(double), (size_t)N * N, f) != (size_t)N * N) {
        fprintf(stderr, "Read error in matrix body\n"); fclose(f); return 1;
    }
    fclose(f);

    // Exact integer closing-time lower-bound matrix C_m (bit 0 -> +1, bit 1 -> -1, MSB first)
    std::vector<std::vector<int>> S(n, std::vector<int>(m));
    for (int u = 0; u < n; ++u) {
        int pos = 0;
        for (int t = 0; t < m; ++t) {
            pos += (((u >> (m - 1 - t)) & 1) == 0 ? 1 : -1);
            S[u][t] = pos;
        }
    }
    std::vector<int> cmat((size_t)n * n, 0);
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            int cval = -1;
            for (int t = 0; t < m; ++t) {
                if (S[v][t] - S[u][t] == 4) { cval = t + 1; break; }
            }
            if (cval < 0) cval = m + (4 - (S[v][m - 1] - S[u][m - 1])) / 2;
            cmat[(size_t)u * n + v] = cval;
        }
    }

    // --- 1. Full-matrix Gershgorin verification at D = 10^9 ---
    const int64_t D = 1000000000LL;
    std::vector<int64_t> Q_i((size_t)n * n), N0_i((size_t)n * n), N1_i((size_t)N * N);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int64_t q1 = llround(Q[(size_t)i * n + j] * (double)D);
            int64_t q2 = llround(Q[(size_t)j * n + i] * (double)D);
            Q_i[(size_t)i * n + j] = (q1 + q2) / 2;
            int64_t a1 = std::max<int64_t>(0, llround(N0[(size_t)i * n + j] * (double)D));
            int64_t a2 = std::max<int64_t>(0, llround(N0[(size_t)j * n + i] * (double)D));
            N0_i[(size_t)i * n + j] = (a1 + a2) / 2;
        }
    }
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int64_t a1 = std::max<int64_t>(0, llround(N1[(size_t)i * N + j] * (double)D));
            int64_t a2 = std::max<int64_t>(0, llround(N1[(size_t)j * N + i] * (double)D));
            N1_i[(size_t)i * N + j] = (a1 + a2) / 2;
        }
    }
    int64_t c_i = (int64_t)std::floor(c_raw * (double)D);

    std::vector<int64_t> F1_i((size_t)N * N, D);
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            int64_t add = (D / 2) * (int64_t)cmat[(size_t)u * n + v];
            F1_i[(size_t)u * N + (n + v)] += add;
            F1_i[(size_t)(n + v) * N + u] += add;
        }
    }

    std::vector<int64_t> S0_shift((size_t)n * n), S1_shift((size_t)N * N);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            S0_shift[(size_t)i * n + j] =
                Q_i[(size_t)i * n + j] - c_i - N0_i[(size_t)i * n + j] + (i == j ? eps0_i : 0);

    for (int i = 0; i < N; ++i) {
        int a = i >> 1;
        for (int j = 0; j < N; ++j) {
            int b = j >> 1;
            int64_t ltq = Q_i[(size_t)a * n + b];
            if (i < n && j < n) ltq -= Q_i[(size_t)i * n + j];
            if (i >= n && j >= n) ltq -= Q_i[(size_t)(i - n) * n + (j - n)];
            S1_shift[(size_t)i * N + j] =
                F1_i[(size_t)i * N + j] - ltq - N1_i[(size_t)i * N + j] + (i == j ? eps1_i : 0);
        }
    }

    std::vector<double> L0_f((size_t)n * n), L1_f((size_t)N * N);
    for (size_t k = 0; k < (size_t)n * n; ++k) L0_f[k] = (double)S0_shift[k] / (double)D;
    for (size_t k = 0; k < (size_t)N * N; ++k) L1_f[k] = (double)S1_shift[k] / (double)D;
    int info0 = cholesky_lower_f64(n, L0_f);
    int info1 = cholesky_lower_f64(N, L1_f);
    if (info0 != 0 || info1 != 0) {
        fprintf(stderr, "Cholesky failed: info0=%d info1=%d (pass larger eps0_i eps1_i)\n",
                info0, info1);
        return 1;
    }

    i128 gersh0 = exact_gershgorin_i128(n, S0_shift, L0_f, D);
    i128 gersh1 = exact_gershgorin_i128(N, S1_shift, L1_f, D);
    i128 D2 = (i128)D * (i128)D;
    i128 num = (i128)c_i * (i128)D - ((i128)eps0_i * (i128)D + gersh0);
    i128 den = D2 + ((i128)eps1_i * (i128)D + gersh1);

    printf("=== PURE C++ EXACT __int128 VERIFICATION OF %s ===\n", fname);
    printf("  m=%d (Q %dx%d, H %dx%d), header c=%.12f, header f64_lb=%.12f\n",
           m, n, n, N, N, c_raw, lb_raw);
    printf("[1] Full-matrix Gershgorin (D=10^9, eps0_i=%lld, eps1_i=%lld):\n",
           (long long)eps0_i, (long long)eps1_i);
    printf("  gersh0   = "); print_i128(gersh0); printf(" / 10^18\n");
    printf("  gersh1   = "); print_i128(gersh1); printf(" / 10^18\n");
    printf("  EXACT LB = "); print_i128(num); printf(" / "); print_i128(den);
    printf(" = %.12f\n", (double)num / (double)den);
    if ((i128)4 * num <= (i128)17 * den) {
        printf("  FAIL: Gershgorin bound did not exceed 17/4\n");
        return 1;
    }
    printf("  PASS: 4 * num > 17 * den  ==>  R^s >= R_dir > 17/4 = 4.25\n");
    return 0;
}
