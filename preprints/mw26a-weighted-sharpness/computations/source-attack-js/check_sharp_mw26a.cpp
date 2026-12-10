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
static mpq_class eval_q(const PolyZ &p, const mpq_class &x) {
    int d = deg(p);
    mpq_class val = p[d];
    for (int r = d - 1; r >= 0; --r) val = val * x + p[r];
    return val;
}
static int count_roots_le(const std::vector<PolyZ> &seq, const mpz_class &num, int shift) {
    int d = deg(seq[0]);
    std::vector<int> s;
    s.reserve(seq.size());
    for (const auto &p : seq) s.push_back(eval_sign_dyadic(p, num, shift));
    return d - sign_changes(s);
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

static bool has_ci(const PolyZ &p1, const PolyZ &p2, mpz_class &wnum, int &wshift, int &c1o, int &c2o) {
    int d = deg(p1);
    auto seq1 = build_sturm_seq(p1);
    auto seq2 = build_sturm_seq(p2);
    for (int j = 1; j <= d; ++j) {
        mpz_class lo = -1, hi = 0;
        int s = 0;
        for (int iter = 0; iter < 500; ++iter) {
            int c2_lo = count_roots_le(seq2, lo, s);
            int c2_hi = count_roots_le(seq2, hi, s);
            if (c2_lo >= j + 1) {
                int c1_lo = count_roots_le(seq1, lo, s);
                if (c2_lo - c1_lo >= 2) { wnum = lo; wshift = s; c1o = c1_lo; c2o = c2_lo; return false; }
            }
            if (c2_hi <= j - 2) {
                int c1_hi = count_roots_le(seq1, hi, s);
                if (c1_hi - c2_hi >= 2) { wnum = hi; wshift = s; c1o = c1_hi; c2o = c2_hi; return false; }
            }
            if (c2_lo >= j - 1 && c2_hi <= j) break;
            mpz_class mid = lo + hi;
            ++s; lo *= 2; hi *= 2;
            if (count_roots_le(seq1, mid, s) >= j) hi = mid;
            else lo = mid;
        }
    }
    return true;
}

int main() {
    std::cout << "=== 1. Check i = k - 3 (retaining 3 barred letters) for k = 7 .. 50 ===\n";
    for (int k = 7; k <= 50; ++k) {
        int i = k - 3;
        std::set<int> Smin, Smax;
        for (int r = 1; r <= i; ++r) Smin.insert(r);
        for (int r = k - i + 1; r <= k; ++r) Smax.insert(r);
        PolyZ p1 = compute_BkS(k, Smin);
        PolyZ p2 = compute_BkS(k, Smax);
        mpz_class wn; int ws, c1, c2;
        if (!has_ci(p1, p2, wn, ws, c1, c2)) {
            std::cout << "  i=k-3 FIRST FAIL at k=" << k << ", i=" << i
                      << " (deg " << deg(p1) << ", c1=" << c1 << ", c2=" << c2
                      << " at u=" << wn << "/2^" << ws << ")\n" << std::flush;
            // Also find explicit integer (a, b) making a*A_{k,Smin} + b*A_{k,Smax} non-real-rooted!
            PolyZ a1 = compute_AkS(k, Smin);
            PolyZ a2 = compute_AkS(k, Smax);
            mpq_class u(wn, mpz_class(1) << ws);
            mpq_class t = u / (1 + u);
            mpq_class v1 = eval_q(a1, t), v2 = eval_q(a2, t);
            // Notice at t, v1 and v2 have the SAME sign! Ratio = |v1 / v2|.
            mpq_class rat = abs(v1 / v2);
            mpz_class b_approx = rat.get_num() / rat.get_den();
            if (b_approx < 1) b_approx = 1;
            for (int m : {1, 2, 3, 5, 10}) {
                for (int div : {1, 2, 3, 5, 10}) {
                    mpz_class a = div, b = b_approx * m;
                    PolyZ comb(a1.size());
                    for (size_t idx = 0; idx < a1.size(); ++idx) comb[idx] = a * a1[idx] + b * a2[idx];
                    int rr = sturm_real_roots_sqfree(comb);
                    if (rr >= 0 && rr < deg(comb)) {
                        std::cout << "    EXPLICIT WITNESS: " << a << "*A_{" << k << ",Smin} + " << b
                                  << "*A_{" << k << ",Smax} has " << rr << "/" << deg(comb) << " real roots!\n";
                        break;
                    }
                }
            }
            break;
        }
    }

    std::cout << "\n=== 2. Check ALL (k, i) with 7 <= k <= 15, 4 <= i <= k-3 for (S_min, S_max) common interlacer ===\n";
    for (int k = 7; k <= 15; ++k) {
        for (int i = 4; i <= k - 3; ++i) {
            std::set<int> Smin, Smax;
            for (int r = 1; r <= i; ++r) Smin.insert(r);
            for (int r = k - i + 1; r <= k; ++r) Smax.insert(r);
            PolyZ p1 = compute_BkS(k, Smin);
            PolyZ p2 = compute_BkS(k, Smax);
            mpz_class wn; int ws, c1, c2;
            if (!has_ci(p1, p2, wn, ws, c1, c2)) {
                std::cout << "  NO CI at (k=" << k << ", i=" << i << ", deg=" << deg(p1)
                          << "): c1=" << c1 << ", c2=" << c2 << " at u=" << wn << "/2^" << ws << "\n";
            }
        }
    }

    std::cout << "\n=== 3. Explicit non-real-rooted integer combination witness for i=4, k=31 ===\n";
    {
        int k = 31, i = 4;
        std::set<int> Smin = {1, 2, 3, 4}, Smax = {28, 29, 30, 31};
        PolyZ a1 = compute_AkS(k, Smin);
        PolyZ a2 = compute_AkS(k, Smax);
        mpq_class u(-3977, 4096);
        mpq_class t = u / (1 + u); // -3977 / 119
        mpq_class v1 = eval_q(a1, t), v2 = eval_q(a2, t);
        mpq_class rat = abs(v1 / v2);
        mpz_class b0 = rat.get_num() / rat.get_den();
        if (b0 < 1) b0 = 1;
        std::cout << "  At t = " << t << ", |A_{31,Smin}(t) / A_{31,Smax}(t)| ~ " << b0 << "\n";
        bool done = false;
        for (int e = -3; e <= 3 && !done; ++e) {
            mpz_class a = (e < 0) ? (mpz_class(1) << (-e)) : mpz_class(1);
            mpz_class b = (e > 0) ? (b0 << e) : b0;
            PolyZ comb(a1.size());
            for (size_t idx = 0; idx < a1.size(); ++idx) comb[idx] = a * a1[idx] + b * a2[idx];
            int rr = sturm_real_roots_sqfree(comb);
            if (rr >= 0 && rr < deg(comb)) {
                std::cout << "  EXACT WITNESS for i=4, k=31: " << a << "*A_{31,{1,2,3,4}} + " << b
                          << "*A_{31,{28,29,30,31}} has " << rr << "/" << deg(comb) << " real roots!\n";
                done = true;
            }
        }
    }
    return 0;
}
