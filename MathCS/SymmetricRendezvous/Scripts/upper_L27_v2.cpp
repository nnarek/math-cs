#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct Block {
    vector<int8_t> b;
    vector<int8_t> s;
};

Block make_block(const vector<int8_t>& mv) {
    Block blk;
    blk.b = mv;
    blk.s.resize(mv.size());
    int acc = 0;
    for (size_t i = 0; i < mv.size(); ++i) {
        acc += mv[i];
        blk.s[i] = (int8_t)acc;
    }
    return blk;
}

inline void eval_pair(const Block& A, const Block& B, int L, double& m_val, double& q_val) {
    int t_opp = L, t_pp = L, t_mm = L;
    bool met_opp = false, met_pp = false, met_mm = false;
    const int8_t* sa = A.s.data();
    const int8_t* sb = B.s.data();
    for (int t = 0; t < L; ++t) {
        if (!met_opp && sa[t] + sb[t] <= -2) { met_opp = true; t_opp = t + 1; }
        int diff = sa[t] - sb[t];
        if (!met_pp && diff >= 2) { met_pp = true; t_pp = t + 1; }
        if (!met_mm && diff <= -2) { met_mm = true; t_mm = t + 1; }
    }
    m_val = 0.25 * (1.0 + t_opp + t_pp + t_mm);
    q_val = 0.25 * ((!met_pp ? 1.0 : 0.0) + (!met_mm ? 1.0 : 0.0));
}

double optimize_monotone(const vector<Block>& pool, vector<double>& p, int fw_iters = 90000) {
    int n = (int)pool.size();
    int L = (int)pool[0].b.size();
    vector<float> M((size_t)n * n), Q((size_t)n * n);
    #pragma omp parallel for schedule(dynamic, 32)
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            double mv, qv;
            eval_pair(pool[i], pool[j], L, mv, qv);
            M[(size_t)i * n + j] = M[(size_t)j * n + i] = (float)mv;
            Q[(size_t)i * n + j] = Q[(size_t)j * n + i] = (float)qv;
        }
    }
    double sp = 0;
    for (double x : p) sp += x;
    for (double& x : p) x /= sp;

    vector<double> Mp(n, 0.0), Qp(n, 0.0);
    auto recompute = [&]() {
        #pragma omp parallel for schedule(static)
        for (int i = 0; i < n; ++i) {
            double sm = 0, sq = 0;
            const float* mi = &M[(size_t)i * n];
            const float* qi = &Q[(size_t)i * n];
            for (int j = 0; j < n; ++j) {
                double pj = p[j];
                if (pj > 0.0) { sm += mi[j] * pj; sq += qi[j] * pj; }
            }
            Mp[i] = sm;
            Qp[i] = sq;
        }
    };
    recompute();

    for (int it = 0; it < fw_iters; ++it) {
        if (it > 0 && it % 5000 == 0) recompute();
        double num = 0, qtot = 0;
        for (int i = 0; i < n; ++i) { num += p[i] * Mp[i]; qtot += p[i] * Qp[i]; }
        double val = num / (1.0 - qtot);
        int bi = 0, wi = -1;
        double bg = 1e100, wg = -1e100;
        for (int i = 0; i < n; ++i) {
            double g = Mp[i] + val * Qp[i];
            if (g < bg) { bg = g; bi = i; }
            if (p[i] > 1e-13 && g > wg) { wg = g; wi = i; }
        }
        if (wi == -1 || wg - bg < 1e-12) break;
        double Cbb = M[(size_t)bi * n + bi] + val * Q[(size_t)bi * n + bi];
        double Cbw = M[(size_t)bi * n + wi] + val * Q[(size_t)bi * n + wi];
        double Cww = M[(size_t)wi * n + wi] + val * Q[(size_t)wi * n + wi];
        double quad = Cbb - 2.0 * Cbw + Cww;
        double lin = 2.0 * (bg - wg);
        double alpha = p[wi];
        if (quad > 1e-15) alpha = min(alpha, -lin / (2.0 * quad));
        if (alpha <= 0) break;
        p[bi] += alpha;
        p[wi] -= alpha;
        const float* m_bi = &M[(size_t)bi * n];
        const float* m_wi = &M[(size_t)wi * n];
        const float* q_bi = &Q[(size_t)bi * n];
        const float* q_wi = &Q[(size_t)wi * n];
        for (int i = 0; i < n; ++i) {
            Mp[i] += alpha * (m_bi[i] - m_wi[i]);
            Qp[i] += alpha * (q_bi[i] - q_wi[i]);
        }
    }
    recompute();
    double num = 0, qtot = 0;
    for (int i = 0; i < n; ++i) { num += p[i] * Mp[i]; qtot += p[i] * Qp[i]; }
    return num / (1.0 - qtot);
}

void prune(vector<Block>& pool, vector<double>& p, double thresh = 1e-8, int max_keep = 5500) {
    vector<int> idx(pool.size());
    iota(idx.begin(), idx.end(), 0);
    sort(idx.begin(), idx.end(), [&](int a, int b) { return p[a] > p[b]; });
    vector<Block> np;
    vector<double> nw;
    double tot = 0;
    for (int i : idx) {
        if (p[i] > thresh && (int)np.size() < max_keep) {
            np.push_back(pool[i]);
            nw.push_back(p[i]);
            tot += p[i];
        }
    }
    for (double& x : nw) x /= tot;
    pool = move(np);
    p = move(nw);
}

void save_strategy(const string& fname, const vector<Block>& pool, const vector<double>& p, double val) {
    ofstream out(fname);
    out << fixed << setprecision(12) << "# val=" << val << " L=" << pool[0].b.size() << " supp=" << pool.size() << "\n";
    for (size_t i = 0; i < pool.size(); ++i) {
        out << p[i] << " ";
        for (int8_t x : pool[i].b) out << (x == 1 ? '+' : '-');
        out << "\n";
    }
}

int main() {
    cout << fixed << setprecision(8);
    mt19937_64 rng(777767);

    vector<Block> pool;
    vector<double> p;
    ifstream in("best_L27_deep.txt");
    string line;
    getline(in, line);
    while (getline(in, line)) {
        stringstream ss(line);
        double w; string s;
        if (ss >> w >> s) {
            vector<int8_t> mv;
            for (char c : s) mv.push_back(c == '+' ? 1 : -1);
            pool.push_back(make_block(mv));
            p.push_back(w);
        }
    }
    int L = (int)pool[0].b.size();
    double val = optimize_monotone(pool, p, 80000);
    cout << "Loaded L=" << L << " val=" << val << " supp=" << pool.size() << endl;
    double best_val = val;

    for (int r = 0; r < 28; ++r) {
        int n = (int)pool.size();
        set<vector<int8_t>> seen;
        for (const auto& blk : pool) seen.insert(blk.b);

        discrete_distribution<int> dist(p.begin(), p.end());
        int trials = 14000;
        vector<vector<int8_t>> prop;
        prop.reserve(trials);
        for (int t = 0; t < trials; ++t) {
            vector<int8_t> mv;
            int mode = t % 4;
            if (mode == 0 || mode == 1) {
                int i1 = dist(rng), i2 = dist(rng);
                int split = 2 + rng() % (L - 3);
                if (pool[i1].s[split] != pool[i2].s[split]) continue;
                mv = pool[i1].b;
                for (int k = split + 1; k < L; ++k) mv[k] = pool[i2].b[k];
            } else if (mode == 2) {
                int idx = dist(rng);
                mv = pool[idx].b;
                int nsw = 1 + (rng() % 3 == 0 ? 1 : 0);
                for (int s = 0; s < nsw; ++s) {
                    int a = 1 + rng() % (L - 1);
                    int b = 1 + rng() % (L - 1);
                    swap(mv[a], mv[b]);
                }
            } else {
                int idx = dist(rng);
                mv = pool[idx].b;
                int a = 1 + rng() % (L - 2);
                int b = a + 1 + rng() % (L - 1 - a);
                reverse(mv.begin() + a, mv.begin() + b + 1);
            }
            if (seen.count(mv)) continue;
            seen.insert(mv);
            prop.push_back(move(mv));
        }

        vector<pair<double, int>> cands;
        #pragma omp parallel
        {
            vector<pair<double, int>> local;
            #pragma omp for schedule(dynamic, 32)
            for (int ci = 0; ci < (int)prop.size(); ++ci) {
                Block cand = make_block(prop[ci]);
                double g = 0;
                for (int j = 0; j < n; ++j) {
                    double mv_j, qv_j;
                    eval_pair(cand, pool[j], L, mv_j, qv_j);
                    g += p[j] * (mv_j + val * qv_j);
                }
                if (g < val - 1e-8) local.push_back({g, ci});
            }
            #pragma omp critical
            cands.insert(cands.end(), local.begin(), local.end());
        }

        if (cands.empty()) break;
        sort(cands.begin(), cands.end());
        int add_cnt = min((int)cands.size(), 260);
        for (int i = 0; i < add_cnt; ++i) {
            pool.push_back(make_block(prop[cands[i].second]));
            p.push_back(0.0);
        }
        val = optimize_monotone(pool, p, 90000);
        prune(pool, p, 1e-8, 5500);
        cout << "L=" << L << " round=" << r << " val=" << val << " supp=" << pool.size() << " (added " << add_cnt << ")" << endl;
        if (val < best_val) {
            best_val = val;
            save_strategy("best_L27_v2.txt", pool, p, val);
        }
    }
    cout << "FINAL L=27 BEST: " << best_val << endl;
    return 0;
}
