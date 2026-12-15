// Build with assertions enabled, see AUDIT-20261214.md.
#include "audit_counter.hpp"
#include <iostream>
#include <random>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "The audit requires assertions"
#endif

using namespace audit;

namespace {
// Only the comparison oracle stores a table indexed by subsets.
Count dp(const Order& p, Mask s, Count* memo) {
    if (!s) return 1;
    if (memo[s]) return memo[s];
    Count value = 0;
    for (Mask t = s; t; t -= low(t))
        if (!(p.pred[index_of(t)] & s)) value += dp(p,s ^ low(t),memo);
    return memo[s] = value;
}

struct Results {
    Count branches[4]{}, orders = 0, extensions = 0;
    void check(const Order& p, int n, bool force = false) {
        Plan plan(p,n);
        // Only profile prices are reusable, at most (n+1)^5 entries.
        // m,y use >= 2 labels apiece, x,s use >= 4.
        constexpr int half = limit/2+1, quarter = limit/4+1;
        static thread_local unsigned char prices[limit+1][half][quarter][half][quarter]{};
        auto& price = prices[n][plan.m][plan.x][plan.y][plan.s];
        if (!price) price = 1+plan.select(n);
        Branch best = Branch(price-1);
        Count actual = evaluate(p,n,plan,best);
        Count small[256], want;
        if (n <= 8) {
            std::fill_n(small, 1u << n, 0);
            want = dp(p,full(n),small);
        } else {
            std::vector<Count> memo(1u << n);
            want = dp(p,full(n),memo.data());
        }
        for (Branch b : {U,A,B,C}) {
            if (b != best && !force) continue;
            Count got = b == best ? actual : evaluate(p,n,plan,b);
            if (got != want) {
                std::cerr << "mismatch " << "UABC"[b] << ' ' << got << " vs " << want << " pred";
                for (int i = 0; i < n; ++i) std::cerr << ' ' << p.pred[i];
                std::cerr << std::endl;
                std::abort();
            }
        }
        ++branches[best];
        ++orders;
        extensions += want;
    }
    void print(int n) const {
        std::cout << n << ' ' << orders << ' ' << extensions;
        for (auto c : branches) std::cout << ' ' << c;
        std::cout << std::endl;
    }
};

// Every extension by the next label has a unique predecessor ideal and
// successor filter. All predecessors must already be below all successors.
template<class Visit>
void enlarge(Order& p, int n, Visit visit) {
    for (Mask down = 0; down <= full(n); ++down) {
        if (image(p.pred,down) & ~down) continue;
        Mask possible = full(n);
        for (Mask t = down; t; t -= low(t)) possible &= p.succ[index_of(t)];
        p.pred[n] = down;
        for (Mask t = down; t; t -= low(t)) p.succ[index_of(t)] |= 1u << n;
        for (Mask up = possible; ; up = (up-1)&possible) {
            if (!(image(p.succ,up)&~up)) {
                p.succ[n] = up;
                for (Mask t = up; t; t -= low(t)) p.pred[index_of(t)] |= 1u << n;
                visit(p);
                for (Mask t = up; t; t -= low(t)) p.pred[index_of(t)] ^= 1u << n;
            }
            if (!up) break;
        }
        for (Mask t = down; t; t -= low(t)) p.succ[index_of(t)] ^= 1u << n;
    }
    p.pred[n] = p.succ[n] = 0;
}

void descend(Order& p, int n, int target, Results& r) {
    if (n == target) return r.check(p,n);
    enlarge(p,n,[&](Order& next) { descend(next,n+1,target,r); });
}
void exhaust(int target) {
    assert(0 <= target && target <= 8);
    std::vector<Order> roots(1);
    int k = std::min(5,target);
    for (int i = 0; i < k; ++i) {
        std::vector<Order> next;
        for (auto& p : roots) enlarge(p,i,[&](Order& q) { next.push_back(q); });
        roots.swap(next);
    }
    Results total;
    #pragma omp parallel
    {
        Results local;
        #pragma omp for schedule(dynamic)
        for (int i = 0; i < int(roots.size()); ++i)
            descend(roots[i],k,target,local);
        #pragma omp critical
        {
            total.orders += local.orders;
            total.extensions += local.extensions;
            for (int i = 0; i < 4; ++i) total.branches[i] += local.branches[i];
        }
    }
    // Independent census check (OEIS A001035).
    constexpr Count expected[] = {1,1,3,19,219,4231,130023,6129859,431723379};
    assert(total.orders == expected[target]);
    total.print(target);
}
Order closed(int n, Rows pred) {
    for (int k = 0; k < n; ++k)
        for (int v = 0; v < n; ++v)
            if (pred[v] >> k & 1) pred[v] |= pred[k];
    Order p{pred};
    for (int v = 0; v < n; ++v) {
        assert(!(pred[v] >> v & 1));
        for (Mask t = pred[v]; t; t -= low(t)) p.succ[index_of(t)] |= 1u << v;
    }
    return p;
}

void random_checks() {
    std::mt19937 rng(20261214);
    // Random topological permutation followed by forward edges at five densities.
    for (int n = 1; n <= 12; ++n) {
        Results r;
        for (int t = 0; t < 500; ++t) {
            std::array<int, limit> labels;
            std::iota(labels.begin(), labels.end(), 0);
            for (int i = n-1; i > 0; --i) std::swap(labels[i],labels[rng()%(i+1)]);
            Rows pred{};
            for (int j = 1; j < n; ++j)
                for (int i = 0; i < j; ++i)
                    if (rng()%100 < (5u << (t%5))) pred[labels[j]] |= 1u << labels[i];
            r.check(closed(n,pred),n,t < 50);
        }
        r.print(n);
    }
}

void adversaries() {
    Results r;
    // Force specified cores separately from whichever matching is chosen.
    auto test = [&](int n, Rows rows, Mask core, Count expected) {
        auto p = closed(n,rows);
        Count memo[256]{};
        assert(n <= 8 && dp(p,full(n),memo) == expected);
        assert((Volume{p,core}.count(n) == expected));
        r.check(p,n,true);
    };
    test(3,{0,1,2},2,1);         // 0 < 1 < 2, common endpoint 1
    test(4,{0,1,2,4},6,1);       // strictly separated
    test(4,{0,0,1,3},6,5);       // 0 < 2, 1 < 3, 0 < 3. Both gate outcomes
    test(2,{0,1},0,1);           // ordered, empty core
    test(2,{},0,2);              // incomparable, empty core
    test(4,{0,1,1,6},9,2);       // incomparable twins with the same interval
    test(4,{0,1,0,2},10,4);      // free singleton plus a chain
    auto path = closed(4,{0,5,0,1}); // greedy takes 0-1, optimum 0-3 and 2-1
    assert(Plan(path,4).m == 1);
    r.check(path,4,true);
    // Four or eight units ordered along a path with central edge encountered first.
    for (int width : {1,2}) {
        int n = 8*width;
        Rows pred{};
        int order[] = {2,0,1,3};
        int prev = -1;
        for (int block : order) for (int k = 0; k < width; ++k) {
            int v = 2*(block*width+k);
            pred[v+1] = 1u << v;
            if (prev >= 0) pred[v+1] |= 1u << prev;
            prev = v;
        }
        auto p = closed(n,pred);
        Plan plan(p,n);
        assert(plan.m == n/2 && plan.x == (width == 1 ? 1 : 4) && plan.s == 1);
        r.check(p,n,true);
    }
    auto fixture = closed(9,{0,1,0,5}); // fence plus five isolates
    assert(Plan(fixture,9).select(9) == C);
    r.check(fixture,9,true);
    assert(r.orders == 11);
    std::cout << "adversaries ";
    r.print(0);
}
} // namespace

int main(int argc, char** argv) {
    assert(argc == 2);
    std::string mode = argv[1];
    if (mode == "random") random_checks();
    else if (mode == "adversaries") adversaries();
    else exhaust(std::stoi(mode));
}
