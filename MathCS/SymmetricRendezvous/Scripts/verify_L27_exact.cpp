#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>

using i128 = __int128_t;
static void print_i128(i128 x) {
    if (x == 0) { putchar('0'); return; }
    if (x < 0) { putchar('-'); x = -x; }
    char b[64]; int p = 0;
    while (x > 0) { b[p++] = '0' + (int)(x % 10); x /= 10; }
    while (p--) putchar(b[p]);
}

int main(int argc, char** argv) {
    const char* path = argc > 1 ? argv[1] : "MathCS/SymmetricRendezvous/Certificates/strategy_L27_425275.txt";
    std::ifstream in(path);
    std::string line;
    std::vector<int64_t> w;
    std::vector<uint32_t> mask;
    int L = -1;
    int bad_disp = 0, bad_head = 0, bad_len = 0;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string pstr, s;
        if (!(iss >> pstr >> s)) continue;
        // Exact decimal integer weight scaled by 10^12
        auto dot = pstr.find('.');
        std::string frac = (dot == std::string::npos) ? "" : pstr.substr(dot + 1);
        while (frac.size() < 12) frac.push_back('0');
        frac = frac.substr(0, 12);
        std::string ip = (dot == std::string::npos) ? pstr : pstr.substr(0, dot);
        int64_t wi = std::stoll(ip) * 1000000000000LL + std::stoll(frac);
        if (L < 0) L = (int)s.size();
        if ((int)s.size() != L) { bad_len++; continue; }
        if (s[0] != '+') bad_head++;
        int disp = 0;
        uint32_t m = 0;
        for (int t = 0; t < L; ++t) {
            if (s[t] == '+') disp += 1;
            else if (s[t] == '-') { disp -= 1; m |= (1u << t); }
            else { bad_len++; }
        }
        if (disp != -1) bad_disp++;
        w.push_back(wi);
        mask.push_back(m);
    }
    int K = (int)w.size();
    i128 D = 0;
    for (int i = 0; i < K; ++i) D += w[i];
    printf("Loaded K=%d, L=%d, bad_len=%d, bad_head=%d, bad_disp=%d, D=", K, L, bad_len, bad_head, bad_disp);
    print_i128(D); printf("\n");

    // Precompute S[i][t] for t=0..L-1 (step t+1)
    std::vector<int8_t> S((size_t)K * L);
    for (int i = 0; i < K; ++i) {
        int pos = 0;
        for (int t = 0; t < L; ++t) {
            pos += ((mask[i] >> t) & 1) ? -1 : 1;
            S[(size_t)i * L + t] = (int8_t)pos;
        }
    }

    // Exact sum over ALL (i, j) in {0..K-1}^2, ALL 4 orientations (+,-), (-,+), (+,+), (-,-)
    // Wait: we multiply sum_mu by 4, sum_q by 4!
    // Wait: (+,-) always meets at t=1 (contributes 1 to mu4, 0 to q4)
    // (-,+): min t in 1..L with S[i][t-1] + S[j][t-1] == -2 (guaranteed <= L when disp == -1!)
    // (+,+): min t in 1..L with S[i][t-1] - S[j][t-1] == 2, else L and +1 to q4!
    // (-,-): min t in 1..L with S[j][t-1] - S[i][t-1] == 2, else L and +1 to q4!
    i128 sum_mu4 = 0; // sum_{i,j} w_i w_j * (t_{pm} + t_{mp} + t_{pp} + t_{mm})
    i128 sum_q4 = 0;  // sum_{i,j} w_i w_j * (unmet_{pp} + unmet_{mm})
    int64_t unmet_mp = 0;
    int64_t unmet_pp = 0;

    // Exploit symmetry: (i, j) and (j, i) have same t_{mp} and swap (t_{pp}, t_{mm})!
    for (int i = 0; i < K; ++i) {
        const int8_t* Si = &S[(size_t)i * L];
        int64_t wi = w[i];
        // Diagonal j = i: t_pm = 1, t_pp = unmet (L), t_mm = unmet (L)
        {
            int tmp = -1;
            for (int t = 0; t < L; ++t) {
                if (Si[t] == -1) { tmp = t + 1; break; }
            }
            if (tmp < 0) { unmet_mp++; tmp = L; }
            i128 ww = (i128)wi * wi;
            sum_mu4 += ww * (1 + tmp + 2 * L);
            sum_q4 += ww * 2;
            unmet_pp++;
        }
        // Off-diagonal j > i (counted twice)
        for (int j = i + 1; j < K; ++j) {
            const int8_t* Sj = &S[(size_t)j * L];
            int tmp = 0, tpp = 0, tmm = 0;
            for (int t = 0; t < L; ++t) {
                int a = Si[t], b = Sj[t];
                if (!tmp && a + b == -2) tmp = t + 1;
                if (!tpp && a - b == 2)  tpp = t + 1;
                if (!tmm && b - a == 2)  tmm = t + 1;
                if (tmp && tpp && tmm) break;
            }
            int qcnt = 0;
            if (!tmp) { unmet_mp += 2; tmp = L; }
            if (!tpp) { tpp = L; qcnt++; unmet_pp++; }
            if (!tmm) { tmm = L; qcnt++; unmet_pp++; }
            i128 ww2 = (i128)2 * wi * w[j];
            sum_mu4 += ww2 * (1 + tmp + tpp + tmm);
            sum_q4 += ww2 * qcnt;
        }
    }
    // E = (sum_mu4 / (4 D^2)) / (1 - sum_q4 / (4 D^2)) = sum_mu4 / (4 D^2 - sum_q4)
    i128 den = (i128)4 * D * D - sum_q4;
    printf("unmet_mp=%lld, unmet_pp=%lld\n", (long long)unmet_mp, (long long)unmet_pp);
    printf("sum_mu4 = "); print_i128(sum_mu4); printf("\n");
    printf("sum_q4  = "); print_i128(sum_q4); printf("\n");
    printf("den     = "); print_i128(den); printf("\n");
    double val = (double)sum_mu4 / (double)den;
    double qval = (double)sum_q4 / (double)((i128)4 * D * D);
    double muval = (double)sum_mu4 / (double)((i128)4 * D * D);
    printf("mu = %.12f, q = %.12f, E_sym = %.12f\n", muval, qval, val);
    // Exact check against 425276 / 100000
    i128 lhs = sum_mu4 * 100000;
    i128 rhs = den * 425276;
    printf("sum_mu4 * 100000 <= den * 425276 ? %s\n", (lhs <= rhs ? "YES (EXACT)" : "NO"));
    // Also check integer truncation precision: D == 10^12?
    return 0;
}
