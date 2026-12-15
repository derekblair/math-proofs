// Small-instance implementation of the audited algorithm. No ideal memoization.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <gmpxx.h>

namespace audit {
using Mask = unsigned;
using Count = unsigned long;
using std::popcount;
constexpr int limit = 20;  // 20! fits in 64 bits. Both satellite halves have size <= 10.
static_assert(sizeof(Count) >= 8);
using Rows = std::array<Mask, limit>;
constexpr auto fact = [] {
    std::array<Count, limit+1> f{1};
    for (int i = 1; i <= limit; ++i) f[i] = f[i-1]*i;
    return f;
}();
inline Count choose(int n, int k) { return fact[n]/fact[k]/fact[n-k]; }
inline Mask low(Mask s) { return s & -s; }
inline Mask full(int n) { return (1u << n)-1; }
inline int index_of(Mask bit) { return std::countr_zero(bit); }
inline Mask image(const Rows& rel, Mask s) {
    Mask out = 0;
    for (; s; s -= low(s)) out |= rel[index_of(s)];
    return out;
}
struct Order { Rows pred{}, succ{}; };  // strict transitive closure, arbitrary labels

// A midpoint is an ideal of the free set. The incoming ideal is already fixed.
template<class Visit>
void halves(Mask free, const Rows& pred, Visit visit) {
    int k = popcount(free)/2;
    for (Mask s = free; ; s = (s-1)&free) {
        if (popcount(s) == k && !(image(pred, s) & (free ^ s))) visit(s);
        if (!s) break;
    }
}

struct Satellites {
    const Rows &pred, &succ;
    using Vector = std::array<Count, limit/2+1>;
    Vector table(Mask core, Mask opt) const {
        int a = popcount(opt);
        Vector out{};
        if (popcount(core) <= 1) {
            int c = popcount(image(succ, core)&opt);
            for (int j = 0; j <= c; ++j)
                for (int i = 0; i <= a-c; ++i)
                    out[i+j] += choose(c,j)*choose(a-c,i)*fact[i+j+bool(core)]/(j+1);
            return out;
        }
        halves(core, pred, [&](Mask l) {
            Mask r = core ^ l, b = image(succ, r)&opt;
            int e = popcount(opt ^ b);
            auto left = table(l, opt ^ b);
            auto right = table(r, b);
            for (int i = 0; i <= e; ++i)
                for (int t = 0; t <= a-e; ++t) {
                    int v = popcount(r)+t-1;
                    for (int j = 0; j <= e-i; ++j)
                        out[i+t+j] += left[i]*right[t]*choose(e-i,j)*(fact[v+j]/fact[v]);
                }
        });
        return out;
    }
    Count all(Mask side) const {
        Mask core = image(pred, side)&side;
        return table(core, side ^ core)[popcount(side ^ core)];
    }
};

inline Count weighted_ideals(const Order& p, int n) {
    Count sum = 0;
    Satellites left{p.pred,p.succ}, right{p.succ,p.pred};
    halves(full(n), p.pred, [&](Mask s) { sum += left.all(s)*right.all(full(n)^s); });
    return sum;
}

// Greedy matching in input order. Record one deletion per matched group for C.
struct Packing {
    Mask hit = 0, singles = 0, delete_one = 0;
    Rows groups{};
    int count = 0, paired = 0, mixed = 0;
    Packing(const Order& p, Rows units, int size) {
        for (int i = 0; i < size; ++i) {
            Mask a = units[i];
            if (!a) continue;
            Mask adj = image(p.pred,a) | image(p.succ,a);
            int j = i+1;
            while (j < size && !(adj & units[j])) ++j;
            if (j == size) {
                groups[count++] = a;
                singles |= a;
            } else {
                Mask b = units[j];
                groups[count++] = a|b;
                hit |= a|b;
                delete_one |= popcount(a) <= popcount(b) ? a : b;
                ++paired;
                mixed += popcount(a|b) == 3;
                units[j] = 0;
            }
        }
    }
};
enum Branch { U, A, B, C };
struct Plan {
    int m, x, y, s;
    Mask core[4]{};  // the A branch has no volume core
    Plan(const Order& p, int n) {
        assert(0 <= n && n <= limit);
        Rows labels{};
        for (int i = 0; i < n; ++i) labels[i] = 1u << i;
        Packing initial(p,labels,n);
        Packing first(p,initial.groups,initial.count);
        Packing second(p,first.groups,first.count);
        m = initial.paired;
        x = first.paired-first.mixed;
        y = first.mixed;
        s = second.paired;
        core[U] = initial.hit;
        core[B] = first.hit;
        core[C] = second.hit | (first.delete_one & second.singles);
    }
    Branch select(int n) const {
        auto power = [](mpq_class base, int k) {
            mpq_class value = 1;
            while (k--) value *= base;
            return value;
        };
        using Q = mpq_class;
        Q cost[] = {
            power(2,n)*power(Q(8,3),m)*power(Q(31,35),x),
            power(Q(5,2),n)*power(Q(24,25),m)*power(Q(35,36),x)*
                power(Q(29,30)*Q(825,841)*Q(49,48),y)*power(Q(48,49),s),
            power(2,n)*power(Q(3,2),m)*power(Q(64,9),x)*power(Q(16,3),y),
            power(2,n)*power(Q(3,2),m)*power(Q(8,3),x+y+2*s)
        };
        return Branch(std::min_element(cost, cost+4)-cost);
    }
};

struct Volume {
    const Order& p;
    Mask core;
    Count d = 1;
    mpz_class sum = 0;
    // Empty upper set means the constant 1. Drop empty lowers before walking.
    struct Factor {
        Mask labels = 0;
        bool lower = false;
        bool zero() const { return lower && !labels; }
        bool seen(Mask end) const { return lower ? !(labels & ~end) : bool(labels & end); }
    };
    struct Term {
        Factor a, b;
        int gate;       // -1 absent, 0 or 1 required
        Mask first, last;
    };
    std::array<Term, limit> terms{};
    // Count each edge of the ideal path once, including its exit endpoint.
    mpz_class walk(Mask start, Mask end, int size) const {
        Mask free = end ^ start;
        if (!free) return 1;
        if (popcount(free) == 1) {
            int z = popcount(end);
            for (int i = 0; i < size; ++i) {
                const auto& t = terms[i];
                if (t.gate >= 0 && !(t.first & start) && (t.first & end)
                    && ((t.last & ~start) == 0) != t.gate) return 0;
                z += t.a.seen(end) + t.b.seen(end);
            }
            assert(d % z == 0);
            return d/z;
        }
        mpz_class value = 0;
        halves(free, p.pred, [&](Mask left) {
            mpz_class a = walk(start, start|left, size);
            if (a != 0) value += a*walk(start|left, end, size);
        });
        return value;
    }
    void expand(Mask rest, int size, long coefficient) {
        if (!rest) {
            sum += coefficient*walk(0, core, size);
            return;
        }
        int a = index_of(rest);
        rest ^= 1u << a;
        Mask mate = (p.pred[a] | p.succ[a]) & rest;
        assert(popcount(mate) <= 1);
        if (!mate) {
            terms[size] = {{p.succ[a]&core}, {}, -1, 0, 0};
            expand(rest, size+1, 2*coefficient);
            if (p.pred[a]&core) {
                terms[size] = {{p.pred[a]&core,true}, {}, -1, 0, 0};
                expand(rest, size+1, -2*coefficient);
            }
            return;
        }
        rest ^= mate;
        int b = index_of(mate);
        assert(!((p.pred[b]|p.succ[b])&rest));
        if (p.pred[a]&mate) std::swap(a,b);
        Factor loA{p.pred[a]&core,true}, hiA{p.succ[a]&core};
        Factor loB{p.pred[b]&core,true}, hiB{p.succ[b]&core};
        auto emit = [&](int c, Factor f, Factor g, int gate = -1) {
            if (f.zero() || g.zero()) return;
            if ((!hiA.labels || !loB.labels) && gate == 0) return;
            terms[size] = {f,g,gate,hiA.labels,loB.labels};
            expand(rest, size+1, c*coefficient);
        };
        // Six signed terms from PairDeadline.twoSlots, scaled by two.
        emit(2,hiA,hiB);  emit(-2,loA,hiB);   emit(2,loA,loB);
        emit(-2,hiA,loB,0); emit(-1,hiA,hiA,1); emit(-1,loB,loB,1);
    }
    Count count(int n) {
        Mask rest = full(n)^core;
        int components = popcount(rest);
        for (Mask s = rest; s; s -= low(s))
            components -= popcount(p.pred[index_of(s)] & rest);
        assert(components >= 0);
        for (int i = 1; i <= n; ++i) d = std::lcm(d, Count(i));
        expand(rest, 0, 1);
        mpz_class divisor = 1u << components;
        for (int i = 0; i < popcount(core); ++i) divisor *= d;
        sum *= fact[n];
        assert(sum > 0 && sum % divisor == 0);
        sum /= divisor;
        assert(sum.fits_ulong_p());
        return sum.get_ui();
    }
};

inline Count evaluate(const Order& p, int n, const Plan& plan, Branch branch) {
    if (branch == A) return weighted_ideals(p,n);
    return Volume{p, plan.core[branch]}.count(n);
}
} // namespace audit
