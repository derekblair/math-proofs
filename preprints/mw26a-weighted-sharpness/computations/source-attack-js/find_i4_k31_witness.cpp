#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <vector>

using PolyZ = std::vector<mpz_class>;

static void trim(PolyZ &p) {
    while (p.size() > 1 && p.back() == 0) p.pop_back();
    if (p.empty()) p.push_back(0);
}
static int deg(const PolyZ &p) {
    if (p.empty() || (p.size() == 1 && p[0] == 0)) return -1;
    return static_cast<int>(p.size()) - 1;
}
static mpz_class content(const PolyZ &p) {
    mpz_class g = 0;
    for (const auto &c : p) {
        if (c != 0) {
            mpz_gcd(g.get_mpz_t(), g.get_mpz_t(), c.get_mpz_t());
            if (g == 1) return 1;
        }
    }
    return g;
}
static void prim_pos_content(PolyZ &p) {
    trim(p);
    if (deg(p) < 0) return;
    mpz_class g = content(p);
    if (g > 1) for (auto &c : p) mpz_divexact(c.get_mpz_t(), c.get_mpz_t(), g.get_mpz_t());
}
static PolyZ deriv(const PolyZ &p) {
    if (p.size() <= 1) return {0};
    PolyZ d(p.size() - 1);
    for (size_t r = 1; r < p.size(); ++r) d[r - 1] = p[r] * static_cast<unsigned long>(r);
    trim(d);
    return d;
}
static PolyZ sign_preserving_rem(const PolyZ &a, const PolyZ &b) {
    PolyZ curr = a;
    trim(curr);
    int db = deg(b);
    mpz_class lb = b[db], abs_lb = abs(lb);
    int sgn_lb = (lb > 0) ? 1 : -1;
    mpz_class g, mul_curr, mul_b;
    while (deg(curr) >= db) {
        int dc = deg(curr);
        mpz_class lc = curr[dc];
        int shift = dc - db;
        mpz_gcd(g.get_mpz_t(), lc.get_mpz_t(), abs_lb.get_mpz_t());
        mpz_divexact(mul_curr.get_mpz_t(), abs_lb.get_mpz_t(), g.get_mpz_t());
        mpz_divexact(mul_b.get_mpz_t(), lc.get_mpz_t(), g.get_mpz_t());
        if (sgn_lb < 0) mul_b = -mul_b;
        for (int r = 0; r <= dc; ++r) curr[r] *= mul_curr;
        for (int r = 0; r <= db; ++r) curr[r + shift] -= mul_b * b[r];
        trim(curr);
        if (deg(curr) >= 0) prim_pos_content(curr);
    }
    return curr;
}
static int sign_changes(const std::vector<int> &s) {
    int prev = 0, ch = 0;
    for (int x : s) {
        if (x == 0) continue;
        if (prev != 0 && prev * x < 0) ++ch;
        prev = x;
    }
    return ch;
}
static std::vector<PolyZ> build_sturm_seq(PolyZ f) {
    prim_pos_content(f);
    if (f.back() < 0) for (auto &c : f) c = -c;
    PolyZ p1 = deriv(f);
    prim_pos_content(p1);
    std::vector<PolyZ> seq = {f, p1};
    while (deg(seq.back()) > 0) {
        PolyZ rem = sign_preserving_rem(seq[seq.size() - 2], seq.back());
        if (deg(rem) < 0) break;
        for (auto &c : rem) c = -c;
        prim_pos_content(rem);
        seq.push_back(std::move(rem));
    }
    return seq;
}
static int sturm_real_roots_sqfree(const PolyZ &f) {
    auto seq = build_sturm_seq(f);
    if (deg(seq.back()) > 0) return -1;
    std::vector<int> s_neg, s_pos;
    for (const auto &p : seq) {
        int d = deg(p);
        int slc = (p.back() > 0) ? 1 : -1;
        s_pos.push_back(slc);
        s_neg.push_back((d % 2 == 0) ? slc : -slc);
    }
    return sign_changes(s_neg) - sign_changes(s_pos);
}
static int eval_sign_dyadic(const PolyZ &p, const mpz_class &num, int shift) {
    int d = deg(p);
    mpz_class val = p[d];
    for (int r = d - 1; r >= 0; --r) {
        val *= num;
        mpz_class term = p[r];
        term <<= (shift * (d - r));
        val += term;
    }
    return (val > 0) ? 1 : (val < 0 ? -1 : 0);
}
static int count_roots_le(const std::vector<PolyZ> &seq, const mpz_class &num, int shift) {
    int d = deg(seq[0]);
    std::vector<int> s;
    s.reserve(seq.size());
    for (const auto &p : seq) s.push_back(eval_sign_dyadic(p, num, shift));
    return d - sign_changes(s);
}
static mpq_class eval_q(const PolyZ &p, const mpq_class &x) {
    int d = deg(p);
    mpq_class val = p[d];
    for (int r = d - 1; r >= 0; --r) val = val * x + p[r];
    return val;
}
static PolyZ apply_DL(int L, const PolyZ &f) {
    int d = deg(f);
    if (d < 0) return {0};
    PolyZ out(d + 2, 0);
    for (int r = 0; r <= d + 1; ++r) {
        mpz_class c_r = (r <= d) ? f[r] : mpz_class(0);
        mpz_class c_prev = (r - 1 >= 0) ? f[r - 1] : mpz_class(0);
        out[r] = c_r * (r + 1) + c_prev * (L - r + 1);
    }
    trim(out);
    return out;
}
static PolyZ compute_AkS(int k, const std::set<int> &S) {
    PolyZ p = {1};
    int len = 0;
    for (int j = 1; j <= k; ++j) {
        if (S.count(j)) { p = apply_DL(len, p); len += 2; }
        else { p = apply_DL(len + 1, apply_DL(len, p)); len += 3; }
    }
    return p;
}
static PolyZ apply_Tk(int k, const PolyZ &f) {
    int d = deg(f);
    if (d < 0) return {0};
    PolyZ out(d + 2, 0);
    for (int r = 0; r <= d + 1; ++r) {
        mpz_class c_r = (r <= d) ? f[r] : mpz_class(0);
        mpz_class c_prev = (r - 1 >= 0) ? f[r - 1] : mpz_class(0);
        out[r] = c_r * (r + 1) + c_prev * (k + r);
    }
    trim(out);
    return out;
}
static PolyZ compute_BkS(int k, const std::set<int> &S) {
    PolyZ p = {1};
    for (int j = 1; j <= k; ++j) {
        if (j == 1) p = S.count(1) ? PolyZ{1} : PolyZ{1, 2};
        else if (S.count(j)) p = apply_Tk(j, p);
        else p = apply_Tk(j, apply_Tk(j, p));
    }
    return p;
}

// Isolate j-th smallest root of seq in (-1, 0) to precision 2^{-bits}
static std::pair<mpq_class, mpq_class> isolate_root(const std::vector<PolyZ> &seq, int j, int bits) {
    mpz_class lo = -1, hi = 0;
    int s = 0;
    for (int it = 0; it < bits; ++it) {
        mpz_class mid = lo + hi;
        ++s; lo *= 2; hi *= 2;
        if (count_roots_le(seq, mid, s) >= j) hi = mid;
        else lo = mid;
    }
    mpz_class den = mpz_class(1) << s;
    return {mpq_class(lo, den), mpq_class(hi, den)};
}

int main() {
    // For k=31, i=4: Smin={1,2,3,4}, Smax={28,29,30,31}.
    // At u = -3977/4096, c1(B_Smin) = 3, c2(B_Smax) = 5!
    // Wait: for a*p1 + b*p2 to lose its two roots in (root_4(p2), root_5(p2)) —
    // Remember: between root_4(p2) and root_5(p2), p2 has OPPOSITE sign to p1!
    // Wait: at u in (root_3(p1), root_4(p1)), p1 has 3 roots to the left (and 57-3=54 to the right => sign +1)!
    // Meanwhile p2 has 5 roots to the left (and 57-5=52 to the right => sign +1) at u > root_5(p2),
    // and between root_4(p2) and root_5(p2), p2 has 4 roots to the left (53 to the right => sign -1)!
    // So on (root_4(p2), root_5(p2)), p1 > 0 and p2 < 0!
    // If a*p1(u) + b*p2(u) > 0 for ALL u in [root_4(p2), root_5(p2)], those two roots disappear!
    // Wait: that requires a/b > max_{u in [r4(p2), r5(p2)]} (-p2(u)/p1(u)), i.e., b/a < min (-p1(u)/p2(u))!
    // Conversely, between root_3(p1) and root_4(p1), p1 < 0 and p2 > 0 (Wait: p2 has 5 roots <= r4(p1),
    // so to the right of r5(p2), p2 > 0; to the left of r4(p1), p1 > 0... wait: at u > r3(p1), 54 roots right => +1,
    // wait: at u just below r5(p2), p1 > 0 and p2 < 0; at u just above r5(p2) and below r4(p1), BOTH p1 > 0 and p2 > 0!).
    // So to wipe out the pair (r4(p2), r5(p2)) WITHOUT creating roots elsewhere, we want a*p1 + b*p2 > 0
    // at the local minimum of p2/p1 in (r4(p2), r5(p2)), wait: if b/a is SMALL, roots stay near p1 (57 real roots)!
    // If b/a is LARGE, roots stay near p2 (57 real roots)!
    // The complex roots appear at the INTERMEDIATE ratio b/a = -p1(u*)/p2(u*) where p1/p2 has a local extremum
    // inside (r4(p2), r5(p2)) — OR inside (r5(p2), r4(p1))? Wait: inside (r4(p2), r5(p2)), p1 > 0 and p2 < 0,
    // so -p1/p2 > 0 goes to +infty at BOTH endpoints r4(p2) and r5(p2), so it has a POSITIVE MINIMUM m_min > 0!
    // Wait: for b/a < m_min: a*p1 + b*p2 > 0 on the ENTIRE interval [r4(p2), r5(p2)]!
    // Wait: if b/a is HUGE (> m_min), a*p1 + b*p2 < 0 inside (r4(p2), r5(p2)), so it HAS two roots there!
    // And what happens on (r3(p1), r4(p2))? Let's locate r3(p1), r4(p2), r5(p2), r4(p1) exactly!
    int k = 31;
    std::set<int> Smin = {1, 2, 3, 4}, Smax = {28, 29, 30, 31};
    PolyZ b1 = compute_BkS(k, Smin);
    PolyZ b2 = compute_BkS(k, Smax);
    auto seq1 = build_sturm_seq(b1);
    auto seq2 = build_sturm_seq(b2);

    auto r3_1 = isolate_root(seq1, 3, 25);
    auto r4_1 = isolate_root(seq1, 4, 25);
    auto r4_2 = isolate_root(seq2, 4, 25);
    auto r5_2 = isolate_root(seq2, 5, 25);
    auto r6_2 = isolate_root(seq2, 6, 25);
    std::cout << "Roots in u of B_{31,Smin} and B_{31,Smax}:\n";
    std::cout << "  r3(Smin) ~ " << r3_1.first.get_d() << "\n";
    std::cout << "  r4(Smax) ~ " << r4_2.first.get_d() << "\n";
    std::cout << "  r5(Smax) ~ " << r5_2.first.get_d() << "\n";
    std::cout << "  r4(Smin) ~ " << r4_1.first.get_d() << "\n";
    std::cout << "  r6(Smax) ~ " << r6_2.first.get_d() << "\n";

    // Sample midpoint of (r4(Smax), r5(Smax)) to get m_min = -b1(u)/b2(u),
    // and midpoint of (r5(Smax), r4(Smin)) to inspect!
    mpq_class mid_45 = (r4_2.second + r5_2.first) / 2;
    mpq_class rat_45 = abs(eval_q(b1, mid_45) / eval_q(b2, mid_45));
    std::cout << "  At mid(r4(Smax), r5(Smax)) = " << mid_45.get_d() << ": |b1/b2| ~ " << rat_45.get_d() << "\n";

    // Wait: remember A_{31,S}(t) = (1-t)^57 B_{31,S}(t/(1-t)), so SAME weights (a, b) work for BOTH B and A!!
    // Search geometrically around rat_45 across [1e-10, 1e+10] * rat_45!
    PolyZ a1 = compute_AkS(k, Smin);
    PolyZ a2 = compute_AkS(k, Smax);

    // Also compute ratio at mid(r3(Smin), r4(Smax)) and mid(r4(Smin), r6(Smax))
    mpq_class mid_34 = (r3_1.second + r4_2.first) / 2;
    mpq_class rat_34 = abs(eval_q(b1, mid_34) / eval_q(b2, mid_34));
    std::cout << "  At mid(r3(Smin), r4(Smax)): |b1/b2| ~ " << rat_34.get_d() << "\n";

    // The exact critical b/a where roots collide is between min(-b1/b2) on (r4_2, r5_2) and max(-b1/b2) on (r3_1, r4_2)?
    // Wait: let's sweep b/a finely from 0.01 * rat_45 to 100 * rat_45!
    mpz_class base_b = rat_45.get_num() / rat_45.get_den();
    if (base_b < 1) base_b = 1;
    std::cout << "  base_b = " << base_b << "\n";

    // Sweep logarithmic grid of (a, b) around base_b (factor 1.25 steps over 40 steps each way)
    bool found = false;
    for (int step = -40; step <= 40 && !found; ++step) {
        // factor = (5/4)^step
        mpq_class fac(1);
        if (step >= 0) {
            for (int s = 0; s < step; ++s) fac *= mpq_class(5, 4);
        } else {
            for (int s = 0; s < -step; ++s) fac *= mpq_class(4, 5);
        }
        mpq_class target_ratio = mpq_class(base_b) * fac;
        // Round to clean integer ratio b / a with a = 1000
        mpz_class a = 1000;
        mpq_class prod = target_ratio * a;
        mpz_class b = prod.get_num() / prod.get_den();
        if (b < 1) b = 1;
        mpz_class g;
        mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
        a /= g; b /= g;
        PolyZ comb(a1.size());
        for (size_t idx = 0; idx < a1.size(); ++idx) comb[idx] = a * a1[idx] + b * a2[idx];
        int rr = sturm_real_roots_sqfree(comb);
        if (rr >= 0 && rr < deg(comb)) {
            std::cout << "  *** FOUND EXACT WITNESS for i=4, k=31! ***\n";
            std::cout << "  " << a << " * A_{31,{1,2,3,4}}(t) + " << b
                      << " * A_{31,{28,29,30,31}}(t) has " << rr << " / " << deg(comb)
                      << " real roots (step=" << step << ")!\n" << std::flush;
            // Simplify to small integer a=1 if b/a rounded works!
            mpz_class b_simple = b / a;
            if (b_simple >= 1) {
                std::vector<mpz_class> cands = {b_simple, mpz_class(b_simple + 1)};
                for (const mpz_class &cand : cands) {
                    for (size_t idx = 0; idx < a1.size(); ++idx) comb[idx] = a1[idx] + cand * a2[idx];
                    int rr2 = sturm_real_roots_sqfree(comb);
                    if (rr2 >= 0 && rr2 < deg(comb)) {
                        std::cout << "  SIMPLIFIED WITNESS: A_{31,{1,2,3,4}}(t) + " << cand
                                  << " * A_{31,{28,29,30,31}}(t) has " << rr2 << " / " << deg(comb)
                                  << " real roots!\n" << std::flush;
                        break;
                    }
                }
            }
            found = true;
        }
    }
    if (!found) {
        std::cout << "  Not found in factor (5/4)^[-40..40]; checking finer ratio around mid_45...\n";
    }
    return 0;
}
