// Deterministic planner for k = 8 (N = 25) shape certificates.
// Reads K8-GOOD-SHAPES.tsv and outputs an exact deterministic JSON plan
// for all 737 shapes not already in Tokushige8.acceptedShapes8 (4 pure-1D + 733 2D).
//
// Usage: plan_k8_shapes <K8-GOOD-SHAPES.tsv> <accepted180_or_empty> <out_plan.json>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

constexpr int N = 25, D = 26, K = 8, NUM_R = 13, L2D = D * N;
using I = std::int64_t;
using T = std::array<int, 3>;
using S = std::vector<std::pair<int, I>>; // sparse (code, coeff), ascending code

std::array<std::vector<T>, D> charts;
std::array<std::array<I, D>, D> choose;
std::map<int, std::vector<S>> banks2d, banks2d_s3;
std::map<int, std::vector<std::vector<I>>> banks1d;
std::array<std::vector<I>, NUM_R> win1d, win2d;

I multi(T const &h) { return choose[h[0] + h[1] + h[2]][h[0]] * choose[h[1] + h[2]][h[1]]; }
T balanced(int n) { int b = n / 3, r = n % 3; return {b + int(r > 0), b + int(r > 1), b}; }
I tau_of(int s) { return multi(balanced(s)); }

// Compare two sparse vectors by their packed enc(2^w) value (largest code dominates).
bool sparse_enc_lt(S const &a, S const &b) {
    int ia = (int)a.size() - 1, ib = (int)b.size() - 1;
    while (ia >= 0 && ib >= 0) {
        if (a[ia].first != b[ib].first) return a[ia].first < b[ib].first;
        if (a[ia].second != b[ib].second) return a[ia].second < b[ib].second;
        --ia; --ib;
    }
    return ia < ib;
}

S dist2d(T const &m, T const &h) {
    static std::array<I, L2D + 1> f;
    f.fill(0);
    for (T const &x : charts[h[0]]) {
        if (x[0] > m[0] || x[1] > m[1] || x[2] > m[2]) continue;
        I mx = multi(x);
        for (T const &y : charts[h[1]]) {
            T z = {m[0] - x[0] - y[0], m[1] - x[1] - y[1], m[2] - x[2] - y[2]};
            if (z[0] < 0 || z[1] < 0 || z[2] < 0) continue;
            int code = D * (x[0] + y[1] + z[2]) + (x[1] + y[2] + z[0]);
            f[code] += mx * multi(y) * multi(z);
        }
    }
    S out;
    for (int i = 0; i <= L2D; ++i) if (f[i]) out.emplace_back(i, f[i]);
    return out;
}

std::vector<I> dist1d(T const &m, T const &h) {
    int s = h[0] + h[1] + h[2];
    std::vector<I> f(s + 1, 0);
    for (T const &x : charts[h[0]]) {
        if (x[0] > m[0] || x[1] > m[1] || x[2] > m[2]) continue;
        I mx = multi(x);
        for (T const &y : charts[h[1]]) {
            T z = {m[0] - x[0] - y[0], m[1] - x[1] - y[1], m[2] - x[2] - y[2]};
            if (z[0] < 0 || z[1] < 0 || z[2] < 0) continue;
            f[x[0] + y[1] + z[2]] += mx * multi(y) * multi(z);
        }
    }
    return f;
}

inline S convolve_fast(S const &q, S const &sp, int max_c) {
    static I tmp[L2D + 1];
    std::fill(tmp, tmp + max_c + 1, 0);
    for (auto [p1, c1] : q)
        for (auto [p2, c2] : sp) tmp[p1 + p2] += c1 * c2;
    S nq;
    nq.reserve(q.size() + sp.size());
    for (int c = 0; c <= max_c; ++c) if (tmp[c]) nq.emplace_back(c, tmp[c]);
    return nq;
}

void init_tables() {
    for (int i = 0; i <= N; ++i) {
        choose[i][0] = choose[i][i] = 1;
        for (int j = 1; j < i; ++j) choose[i][j] = choose[i - 1][j - 1] + choose[i - 1][j];
        for (int a = 0; a <= i; ++a)
            for (int b = 0; a + b <= i; ++b)
                charts[i].push_back({a, b, i - a - b});
    }
    for (int s = 1; s <= N; ++s) {
        T m = balanced(s);
        std::set<std::vector<I>> s1;
        for (T const &h : charts[s]) s1.insert(dist1d(m, h));
        banks1d[s].assign(s1.begin(), s1.end());
    }
    for (int s = 1; s <= 21; ++s) {
        T m = balanced(s);
        T m_neg = {m[0], m[2], m[1]};
        std::set<S> s2, s2s3;
        for (T const &h : charts[s]) {
            S d0 = dist2d(m, h);
            s2.insert(d0);
            std::vector<S> orb = {
                d0,
                dist2d(m, {h[2], h[0], h[1]}),
                dist2d(m, {h[1], h[2], h[0]}),
                dist2d(m_neg, {h[0], h[2], h[1]}),
                dist2d(m_neg, {h[1], h[0], h[2]}),
                dist2d(m_neg, {h[2], h[1], h[0]}),
            };
            s2s3.insert(*std::min_element(orb.begin(), orb.end(), sparse_enc_lt));
        }
        banks2d[s].assign(s2.begin(), s2.end());
        std::sort(banks2d[s].begin(), banks2d[s].end(), sparse_enc_lt);
        banks2d_s3[s].assign(s2s3.begin(), s2s3.end());
        std::sort(banks2d_s3[s].begin(), banks2d_s3[s].end(), sparse_enc_lt);
    }
    for (int r = 0; r < NUM_R; ++r) {
        int i = r + 4;
        int lo = std::max(0, K + 1 - i), hi = K + i;
        win1d[r].resize(N + 1);
        for (int x = 0; x <= N; ++x) win1d[r][x] = (lo <= x && x <= hi) ? 0 : 1;
        win2d[r].resize(L2D + 1);
        for (int c = 0; c <= L2D; ++c) {
            int x = c / D, y = c % D, z = std::max(0, N - x - y);
            win2d[r][c] = (lo <= x && x <= hi && lo <= y && y <= hi && lo <= z && z <= hi) ? 0 : 1;
        }
    }
}

// mod3last-asc canonical ordering: s % 3 != 0 ascending, then s % 3 == 0 ascending.
// Smallest blocks at root (tiny branching factor) and largest/mod3 blocks at suffix (tight DP envelope!).
std::vector<int> mod3last_order(std::vector<int> const &sh) {
    std::vector<int> a, b;
    for (int s : sh) {
        if (s % 3 != 0) a.push_back(s);
        else b.push_back(s);
    }
    std::sort(a.begin(), a.end());
    std::sort(b.begin(), b.end());
    a.insert(a.end(), b.begin(), b.end());
    return a;
}

// Shared suffix envelope caches
struct DagKey {
    int r;
    std::vector<int> suf;
    bool operator<(DagKey const &o) const {
        if (r != o.r) return r < o.r;
        return suf < o.suf;
    }
};

std::map<DagKey, std::vector<I>> cache1d, cache2d;

std::vector<I> const &get_env1d(int r, std::vector<int> const &suf) {
    DagKey key{r, suf};
    auto it = cache1d.find(key);
    if (it != cache1d.end()) return it->second;
    if (suf.empty()) return cache1d[key] = win1d[r];
    std::vector<int> tail(suf.begin() + 1, suf.end());
    auto const &E = get_env1d(r, tail);
    int s = suf[0];
    int pref = (int)E.size() - 1 - s;
    std::vector<I> nxt(pref + 1, 0);
    for (auto const &d : banks1d[s]) {
        for (int a = 0; a <= pref; ++a) {
            I v = 0;
            for (int b = 0; b <= s; ++b) if (d[b]) v += d[b] * E[a + b];
            if (v > nxt[a]) nxt[a] = v;
        }
    }
    return cache1d[key] = std::move(nxt);
}

std::vector<I> const &get_env2d(int r, std::vector<int> const &suf) {
    DagKey key{r, suf};
    auto it = cache2d.find(key);
    if (it != cache2d.end()) return it->second;
    if (suf.empty()) return cache2d[key] = win2d[r];
    std::vector<int> tail(suf.begin() + 1, suf.end());
    auto const &E = get_env2d(r, tail);
    int s = suf[0];
    int pref = (int)E.size() - 1 - D * s;
    std::vector<I> nxt(pref + 1, 0);
    for (auto const &d : banks2d[s]) {
        for (int a = 0; a <= pref; ++a) {
            I v = 0;
            for (auto [c, w] : d) v += w * E[a + c];
            if (v > nxt[a]) nxt[a] = v;
        }
    }
    return cache2d[key] = std::move(nxt);
}

I root1d_bound(int r, std::vector<int> const &ord) {
    std::vector<int> tail(ord.begin() + 1, ord.end());
    auto const &E = get_env1d(r, tail);
    int head = ord[0];
    I best = 0;
    for (auto const &d : banks1d[head]) {
        I v = 0;
        for (int b = 0; b <= head; ++b) if (d[b]) v += d[b] * E[b];
        if (v > best) best = v;
    }
    return best;
}

I root2d_bound(int r, std::vector<int> const &ord) {
    std::vector<int> tail(ord.begin() + 1, ord.end());
    auto const &E = get_env2d(r, tail);
    int head = ord[0];
    I best = 0;
    for (auto const &d : banks2d_s3[head]) {
        I v = 0;
        for (auto [c, w] : d) v += w * E[c];
        if (v > best) best = v;
    }
    return best;
}

// Compute exact BnB maximization (best-first pruning) and count exact Lean bnbFast mults for budget.
struct BnbEnv {
    int r;
    std::vector<int> ord;
    std::vector<bool> is_new;
    std::vector<const std::vector<S>*> bnks;
    std::vector<const std::vector<I>*> envs;
    std::vector<int> pref_after;

    BnbEnv(int r_, std::vector<int> const &ord_) : r(r_), ord(ord_) {
        int m = (int)ord.size();
        is_new.resize(m);
        bnks.resize(m);
        envs.resize(m);
        pref_after.resize(m);
        int pref = 0;
        for (int i = 0; i < m; ++i) {
            is_new[i] = (i == 0 || i == 1 || ord[i] != ord[i - 1]);
            bnks[i] = (i == 0) ? &banks2d_s3[ord[i]] : &banks2d[ord[i]];
            pref += D * ord[i];
            pref_after[i] = pref;
            std::vector<int> tail(ord.begin() + i + 1, ord.end());
            envs[i] = &get_env2d(r, tail);
        }
    }

    I exact_max() const {
        I best = 0;
        int m = (int)ord.size();
        std::function<void(int, int, S const&)> dfs = [&](int lvl, int prev_idx, S const &q) {
            auto const &bnk = *bnks[lvl];
            auto const &E = *envs[lvl];
            int start = is_new[lvl] ? 0 : prev_idx;
            if (lvl == m - 1) {
                for (int idx = start; idx < (int)bnk.size(); ++idx) {
                    I val = 0;
                    for (auto [p1, c1] : q)
                        for (auto [p2, c2] : bnk[idx])
                            if (E[p1 + p2]) val += c1 * c2 * E[p1 + p2];
                    if (val > best) best = val;
                }
                return;
            }
            struct Cand { I ub; int idx; S nq; };
            std::vector<Cand> cands;
            cands.reserve(bnk.size() - start);
            for (int idx = start; idx < (int)bnk.size(); ++idx) {
                S nq = (lvl == 0) ? bnk[idx] : convolve_fast(q, bnk[idx], pref_after[lvl]);
                I ub = 0;
                for (auto [c, w] : nq) ub += w * E[c];
                if (ub > best) cands.push_back({ub, idx, std::move(nq)});
            }
            std::sort(cands.begin(), cands.end(), [](Cand const &a, Cand const &b) { return a.ub > b.ub; });
            for (auto &cd : cands) {
                if (cd.ub <= best) break;
                dfs(lvl + 1, cd.idx, cd.nq);
            }
        };
        S q0 = {{0, 1}};
        dfs(0, 0, q0);
        return best;
    }

    // Exact Lean `bnbFast` simulation returning (ok, lean_mults), with abort limit.
    std::pair<bool, std::uint64_t> sim_bnb(I budget, std::uint64_t limit = 100000000ULL) const {
        int m = (int)ord.size();
        std::uint64_t mults = 0;
        std::function<bool(int, int, S const&)> dfs = [&](int lvl, int prev_idx, S const &q) -> bool {
            if (mults > limit) return false;
            auto const &bnk = *bnks[lvl];
            auto const &E = *envs[lvl];
            int start = is_new[lvl] ? 0 : prev_idx;
            if (lvl == m - 1) {
                for (int idx = start; idx < (int)bnk.size(); ++idx) {
                    mults += 2;
                    if (mults > limit) return false;
                    I val = 0;
                    for (auto [p1, c1] : q)
                        for (auto [p2, c2] : bnk[idx])
                            if (E[p1 + p2]) val += c1 * c2 * E[p1 + p2];
                    if (val > budget) return false;
                }
                return true;
            }
            for (int idx = start; idx < (int)bnk.size(); ++idx) {
                mults += 2;
                if (mults > limit) return false;
                S nq = (lvl == 0) ? bnk[idx] : convolve_fast(q, bnk[idx], pref_after[lvl]);
                I ub = 0;
                for (auto [c, w] : nq) ub += w * E[c];
                if (ub <= budget) continue;
                if (!dfs(lvl + 1, idx, nq)) return false;
            }
            return true;
        };
        S q0 = {{0, 1}};
        bool ok = dfs(0, 0, q0);
        return {ok, mults};
    }
};

struct WinPlan {
    int r;
    std::string mode; // "1d", "2d0", "2dbnb"
    I bound;
    std::uint64_t mults;
};

struct ShapePlan {
    std::vector<int> sh;
    std::vector<int> ord;
    I mass;
    bool is_pure1d;
    std::vector<WinPlan> wins;
};

int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr << "Usage: plan_k8_shapes <K8-GOOD-SHAPES.tsv> <out_plan.json> [accepted180.txt]\n";
        return 1;
    }
    auto t0 = std::chrono::steady_clock::now();
    init_tables();

    std::set<std::vector<int>> accepted180;
    if (argc >= 4) {
        std::ifstream f(argv[3]);
        std::string line;
        while (std::getline(f, line)) {
            if (line.empty()) continue;
            std::istringstream ss(line);
            std::string w;
            std::vector<int> sh;
            while (std::getline(ss, w, ',')) sh.push_back(std::stoi(w));
            accepted180.insert(sh);
        }
    }

    std::vector<std::tuple<std::vector<int>, int, I>> shapes;
    {
        std::ifstream f(argv[1]);
        std::string line;
        while (std::getline(f, line)) {
            if (line.empty()) continue;
            std::istringstream ss(line);
            std::string c0, c1, c2;
            std::getline(ss, c0, '\t');
            std::getline(ss, c1, '\t');
            std::getline(ss, c2, '\t');
            std::vector<int> sh;
            std::istringstream ps(c0);
            std::string w;
            while (std::getline(ps, w, ',')) sh.push_back(std::stoi(w));
            I mass = 1;
            for (int s : sh) mass *= tau_of(s);
            assert(mass == std::stoll(c2));
            shapes.emplace_back(sh, *std::max_element(sh.begin(), sh.end()) > 22 ? 0 : 1, mass);
        }
    }
    assert(shapes.size() == 917);

    std::vector<ShapePlan> plans;
    int n_skip180 = 0, n_new1d = 0, n_2d0 = 0, n_2dbnb = 0;
    std::uint64_t total_bnb_mults = 0;
    std::set<DagKey> used1d, used2d;

    for (auto const &[sh, is_joint, mass] : shapes) {
        if (accepted180.count(sh)) { ++n_skip180; continue; }
        ShapePlan sp;
        sp.sh = sh;
        sp.mass = mass;
        sp.is_pure1d = (is_joint == 0);

        if (sp.is_pure1d) {
            ++n_new1d;
            // Pure 1D shape (4 shapes with max part > 22): order descending
            sp.ord = sh;
            std::sort(sp.ord.rbegin(), sp.ord.rend());
            I sum = 0;
            for (int r = 0; r < NUM_R; ++r) {
                I b1 = root1d_bound(r, sp.ord);
                sp.wins.push_back({r, "1d", 3 * b1, 0});
                sum += 3 * b1;
                for (size_t i = 1; i <= sp.ord.size(); ++i)
                    used1d.insert({r, std::vector<int>(sp.ord.begin() + i, sp.ord.end())});
            }
            assert(sum < mass);
            plans.push_back(std::move(sp));
            continue;
        }

        // 2D shape: mod3last ordering
        sp.ord = mod3last_order(sh);
        std::array<I, NUM_R> b1d{}, b2d0{};
        for (int r = 0; r < NUM_R; ++r) {
            b1d[r] = 3 * root1d_bound(r, sp.ord);
            b2d0[r] = root2d_bound(r, sp.ord);
        }

        // Check if 0-branch works (preferring 1d wherever possible!)
        I sum_min = 0;
        for (int r = 0; r < NUM_R; ++r) sum_min += std::min(b1d[r], b2d0[r]);
        if (sum_min < mass) {
            ++n_2d0;
            // Start all windows on 1d; upgrade to 2d0 in decreasing order of gain (b1d[r] - b2d0[r]) until sum < mass!
            std::vector<int> use2d(NUM_R, 0);
            I cur = 0;
            for (int r = 0; r < NUM_R; ++r) cur += b1d[r];
            std::vector<int> idxs(NUM_R);
            std::iota(idxs.begin(), idxs.end(), 0);
            std::sort(idxs.begin(), idxs.end(), [&](int a, int b) {
                return (b1d[a] - b2d0[a]) > (b1d[b] - b2d0[b]);
            });
            for (int r : idxs) {
                if (cur < mass) break;
                if (b2d0[r] < b1d[r]) {
                    use2d[r] = 1;
                    cur -= (b1d[r] - b2d0[r]);
                }
            }
            assert(cur < mass);
            for (int r = 0; r < NUM_R; ++r) {
                if (use2d[r]) {
                    sp.wins.push_back({r, "2d0", b2d0[r], 0});
                    for (size_t i = 1; i <= sp.ord.size(); ++i)
                        used2d.insert({r, std::vector<int>(sp.ord.begin() + i, sp.ord.end())});
                } else {
                    sp.wins.push_back({r, "1d", b1d[r], 0});
                    for (size_t i = 1; i <= sp.ord.size(); ++i)
                        used1d.insert({r, std::vector<int>(sp.ord.begin() + i, sp.ord.end())});
                }
            }
            plans.push_back(std::move(sp));
            continue;
        }

        // Needs BnB on 1 or more windows!
        ++n_2dbnb;
        // Identify windows with potential 2D gain (typically r = 0..5, where b2d0 < b1d or b2d0 > 0).
        // Start with exact_max on all active 2D windows where b2d0 > 0 (stopping once we find active set,
        // actually computing exact_max on all windows with b2d0 > 0 and r < 8 takes milliseconds!).
        std::array<I, NUM_R> base_b{};
        std::vector<int> act;
        I fixed_sum = 0;
        for (int r = 0; r < NUM_R; ++r) {
            if (b1d[r] <= b2d0[r] && b1d[r] == 0) {
                base_b[r] = 0;
            } else if (r >= 7 && b1d[r] <= b2d0[r]) {
                base_b[r] = b1d[r];
                fixed_sum += b1d[r];
            } else {
                act.push_back(r);
            }
        }
        std::vector<BnbEnv> envs;
        envs.reserve(act.size());
        std::vector<I> base_act(act.size()), r0_act(act.size());
        I sum_base = fixed_sum;
        for (size_t i = 0; i < act.size(); ++i) {
            int r = act[i];
            envs.emplace_back(r, sp.ord);
            r0_act[i] = b2d0[r];
            base_act[i] = envs.back().exact_max();
            sum_base += base_act[i];
        }
        if (sum_base >= mass) {
            std::cerr << "FAIL shape:";
            for (int s : sh) std::cerr << " " << s;
            std::cerr << " sum_base=" << sum_base << " mass=" << mass << "\n";
            return 2;
        }
        I slack = (mass - 1) - sum_base;
        // Allocate slack across act using proportional init + coordinate descent!
        std::vector<I> bounds = base_act;
        std::vector<I> gaps(act.size());
        I sum_gaps = 0;
        for (size_t i = 0; i < act.size(); ++i) {
            gaps[i] = std::max<I>(0, r0_act[i] - base_act[i]);
            sum_gaps += gaps[i];
        }
        I used = 0;
        for (size_t i = 0; i < act.size(); ++i) {
            I add = (sum_gaps > 0) ? (I)(((__int128)slack * gaps[i]) / sum_gaps) : 0;
            bounds[i] += add;
            used += add;
        }
        I rem = slack - used;
        for (size_t i = 0; i < act.size() && rem > 0; ++i)
            if (gaps[i] > 0) { bounds[i] += 1; --rem; }
        if (rem > 0 && !bounds.empty()) bounds[0] += rem;

        auto eval_i = [&](size_t i, I b, std::uint64_t lim) -> std::uint64_t {
            if (b >= r0_act[i]) return 0;
            auto [ok, m] = envs[i].sim_bnb(b, lim);
            return ok ? m : lim + 10000;
        };
        std::uint64_t lim_each = 400000;
        std::vector<std::uint64_t> cur_m(act.size());
        for (size_t i = 0; i < act.size(); ++i) cur_m[i] = eval_i(i, bounds[i], lim_each);
        for (int frac : {4, 8, 16, 32, 64, 128}) {
            I step = std::max<I>(1, slack / frac);
            for (int it = 0; it < 24; ++it) {
                size_t worst = std::max_element(cur_m.begin(), cur_m.end()) - cur_m.begin();
                if (cur_m[worst] == 0) break;
                std::uint64_t new_wm = eval_i(worst, bounds[worst] + step, cur_m[worst] + 1);
                if (new_wm >= cur_m[worst]) break;
                std::uint64_t gain_w = cur_m[worst] - new_wm;
                std::uint64_t best_net = 0;
                int best_d = -1;
                std::uint64_t best_dm = 0;
                for (size_t d = 0; d < act.size(); ++d) {
                    if (d == worst || bounds[d] - step < base_act[d]) continue;
                    std::uint64_t new_dm = eval_i(d, bounds[d] - step, cur_m[d] + gain_w);
                    if (new_dm < cur_m[d] + gain_w) {
                        std::uint64_t net = gain_w - (new_dm - cur_m[d]);
                        if (net > best_net) { best_net = net; best_d = (int)d; best_dm = new_dm; }
                    }
                }
                if (best_d < 0) break;
                bounds[worst] += step; bounds[best_d] -= step;
                cur_m[worst] = new_wm; cur_m[best_d] = best_dm;
            }
        }

        std::array<std::string, NUM_R> mode;
        std::array<I, NUM_R> final_b{};
        for (int r = 0; r < NUM_R; ++r) { mode[r] = "1d"; final_b[r] = base_b[r]; }
        for (size_t i = 0; i < act.size(); ++i) {
            int r = act[i];
            if (bounds[i] >= b1d[r]) {
                mode[r] = "1d";
                final_b[r] = b1d[r];
            } else if (bounds[i] >= b2d0[r]) {
                mode[r] = "2d0";
                final_b[r] = b2d0[r];
            } else {
                mode[r] = "2dbnb";
                final_b[r] = bounds[i];
            }
        }

        I check_sum = 0;
        for (int r = 0; r < NUM_R; ++r) {
            check_sum += final_b[r];
            std::uint64_t mults = 0;
            if (mode[r] == "2dbnb") {
                BnbEnv env(r, sp.ord);
                auto [ok, mcnt] = env.sim_bnb(final_b[r]);
                assert(ok);
                mults = mcnt;
                total_bnb_mults += mcnt;
                for (size_t i = 1; i <= sp.ord.size(); ++i)
                    used2d.insert({r, std::vector<int>(sp.ord.begin() + i, sp.ord.end())});
            } else if (mode[r] == "2d0") {
                for (size_t i = 1; i <= sp.ord.size(); ++i)
                    used2d.insert({r, std::vector<int>(sp.ord.begin() + i, sp.ord.end())});
            } else {
                for (size_t i = 1; i <= sp.ord.size(); ++i)
                    used1d.insert({r, std::vector<int>(sp.ord.begin() + i, sp.ord.end())});
            }
            sp.wins.push_back({r, mode[r], final_b[r], mults});
        }
        assert(check_sum < mass);
        plans.push_back(std::move(sp));
    }

    // Count DAG step mults
    std::uint64_t dag2d_mults = 0, dag1d_mults = 0;
    for (auto const &k : used2d) if (!k.suf.empty()) dag2d_mults += banks2d[k.suf[0]].size();
    for (auto const &k : used1d) if (!k.suf.empty()) dag1d_mults += banks1d[k.suf[0]].size();

    auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "DONE in " << dt << "s: skip180=" << n_skip180
              << " new1d=" << n_new1d << " 2d0=" << n_2d0 << " 2dbnb=" << n_2dbnb
              << "\n  used1d_nodes=" << used1d.size() << " (step_mults=" << dag1d_mults << ")"
              << "\n  used2d_nodes=" << used2d.size() << " (step_mults=" << dag2d_mults << ")"
              << "\n  total_bnb_mults=" << total_bnb_mults << "\n";

    // Write compact deterministic JSON plan
    std::ofstream out(argv[2]);
    out << "{\n\"dag1d\": [\n";
    bool first = true;
    // Emit DAG nodes sorted by (suf.size(), r, suf) so parents precede children!
    std::vector<DagKey> d1(used1d.begin(), used1d.end());
    std::sort(d1.begin(), d1.end(), [](DagKey const &a, DagKey const &b) {
        if (a.suf.size() != b.suf.size()) return a.suf.size() < b.suf.size();
        return a < b;
    });
    for (auto const &k : d1) {
        if (!first) out << ",\n";
        first = false;
        auto const &E = get_env1d(k.r, k.suf);
        out << "{\"r\":" << k.r << ",\"suf\":[";
        for (size_t i = 0; i < k.suf.size(); ++i) out << (i ? "," : "") << k.suf[i];
        out << "],\"E\":[";
        for (size_t i = 0; i < E.size(); ++i) out << (i ? "," : "") << E[i];
        out << "]}";
    }
    out << "\n],\n\"dag2d\": [\n";
    first = true;
    std::vector<DagKey> d2(used2d.begin(), used2d.end());
    std::sort(d2.begin(), d2.end(), [](DagKey const &a, DagKey const &b) {
        if (a.suf.size() != b.suf.size()) return a.suf.size() < b.suf.size();
        return a < b;
    });
    for (auto const &k : d2) {
        if (!first) out << ",\n";
        first = false;
        auto const &E = get_env2d(k.r, k.suf);
        out << "{\"r\":" << k.r << ",\"suf\":[";
        for (size_t i = 0; i < k.suf.size(); ++i) out << (i ? "," : "") << k.suf[i];
        out << "],\"E\":[";
        for (size_t i = 0; i < E.size(); ++i) out << (i ? "," : "") << E[i];
        out << "]}";
    }
    out << "\n],\n\"shapes\": [\n";
    first = true;
    for (auto const &sp : plans) {
        if (!first) out << ",\n";
        first = false;
        out << "{\"sh\":[";
        for (size_t i = 0; i < sp.sh.size(); ++i) out << (i ? "," : "") << sp.sh[i];
        out << "],\"ord\":[";
        for (size_t i = 0; i < sp.ord.size(); ++i) out << (i ? "," : "") << sp.ord[i];
        out << "],\"mass\":" << sp.mass << ",\"pure1d\":" << (sp.is_pure1d ? "true" : "false")
            << ",\"wins\":[";
        for (size_t i = 0; i < sp.wins.size(); ++i) {
            auto const &w = sp.wins[i];
            out << (i ? "," : "") << "{\"r\":" << w.r << ",\"mode\":\"" << w.mode
                << "\",\"bound\":" << w.bound << ",\"mults\":" << w.mults << "}";
        }
        out << "]}";
    }
    out << "\n]\n}\n";
    return 0;
}
