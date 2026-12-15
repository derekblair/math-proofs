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

// Compute all B_{k,S} for |S|=i, isolate roots in (-1, 0) using exact Sturm bisection to 24 bits,
// and check if min_S(r_{j+1}) > max_S(r_j) for all j=1..d-1 (strictly certifying a common interlacer
// for the ENTIRE family {B_{k,S} : |S|=i}!!).
int main() {
    for (int k = 7; k <= 12; ++k) {
        // Generate all subsets of size 4..k-3 via DP on prefix
        // Wait: just iterate bitmasks for k <= 12 (2^12 = 4096 subsets!)
        for (int i = 4; i <= k - 3; ++i) {
            int d = 2 * k - i - 1;
            // Track exact dyadic upper bound on max_S(r_j) and lower bound on min_S(r_j) at shift = 28
            const int BITS = 28;
            std::vector<mpz_class> max_hi(d + 1, -(mpz_class(1) << BITS));
            std::vector<mpz_class> min_lo(d + 1, mpz_class(0));
            int count = 0;
            for (int mask = 0; mask < (1 << k); ++mask) {
                if (__builtin_popcount(mask) != i) continue;
                ++count;
                PolyZ p = {1};
                for (int j = 1; j <= k; ++j) {
                    bool inS = (mask >> (j - 1)) & 1;
                    if (j == 1) p = inS ? PolyZ{1} : PolyZ{1, 2};
                    else if (inS) p = apply_Tk(j, p);
                    else p = apply_Tk(j, apply_Tk(j, p));
                }
                auto seq = build_sturm_seq(p);
                // Strengthen the shipped checker: verify every root-isolation
                // precondition instead of relying on the summand theorem.
                if (deg(p) != d || deg(seq.back()) != 0) {
                    std::cerr << "FAIL degree/squarefree k=" << k << " i=" << i << " mask=" << mask << "\n";
                    return 1;
                }
                std::vector<int> minus_inf, plus_inf, at_minus_one, at_zero;
                for (const auto &q : seq) {
                    int lc = q.back() > 0 ? 1 : -1;
                    minus_inf.push_back((deg(q) % 2) ? -lc : lc);
                    plus_inf.push_back(lc);
                    at_minus_one.push_back(eval_sign_dyadic(q, -1, 0));
                    at_zero.push_back(eval_sign_dyadic(q, 0, 0));
                }
                if (sign_changes(minus_inf) != d || sign_changes(plus_inf) != 0 ||
                    sign_changes(at_minus_one) != d || sign_changes(at_zero) != 0 ||
                    eval_sign_dyadic(p, -1, 0) == 0 || eval_sign_dyadic(p, 0, 0) == 0) {
                    std::cerr << "FAIL root preconditions k=" << k << " i=" << i << " mask=" << mask << "\n";
                    return 1;
                }
                // Isolate each root j=1..d to BITS bits
                for (int j = 1; j <= d; ++j) {
                    mpz_class lo = -1, hi = 0;
                    for (int s = 1; s <= BITS; ++s) {
                        mpz_class mid = lo + hi;
                        lo *= 2; hi *= 2;
                        if (count_roots_le(seq, mid, s) >= j) hi = mid;
                        else lo = mid;
                    }
                    if (hi > max_hi[j]) max_hi[j] = hi;
                    if (lo < min_lo[j]) min_lo[j] = lo;
                }
            }
            // Check if for every j=1..d-1, max_hi[j] < min_lo[j+1]!
            // Wait: if max_hi[j] < min_lo[j+1], then the midpoint (max_hi[j] + min_lo[j+1])/2
            // is a CERTIFIED common interlacer root between root_j and root_{j+1} for ALL C(k,i) polynomials!
            bool certified_ci = true;
            mpz_class min_gap = (mpz_class(1) << BITS);
            int fail_j = -1;
            for (int j = 1; j < d; ++j) {
                mpz_class gap = min_lo[j + 1] - max_hi[j];
                if (gap < min_gap) min_gap = gap;
                if (max_hi[j] >= min_lo[j + 1]) {
                    certified_ci = false;
                    fail_j = j;
                    break;
                }
            }
            std::cout << "k=" << k << ", i=" << i << " (C(k,i)=" << count << ", deg=" << d
                      << "): ENTIRE family has certified common interlacer? "
                      << (certified_ci ? "YES" : "NO/INDETERMINATE")
                      << (fail_j >= 0 ? (" at j=" + std::to_string(fail_j)) : "") << "; minimum dyadic gap=" << min_gap << "/2^" << BITS << "\n" << std::flush;
            if (!certified_ci) return 1;
        }
    }
    return 0;
}
