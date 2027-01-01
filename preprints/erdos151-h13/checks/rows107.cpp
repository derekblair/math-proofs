// The two 41-incidence profiles with two blanks at 131 edges.
// Enumerate the induced graph on the vertices below degree eight.
// Only necessary conditions are used. See rows107.py for the proof.
// With --two-floors, only sevens require a low neighbor. See weakrows108.py.
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#ifdef NDEBUG
#error Assertions required
#endif

namespace {
using std::popcount;
using std::countr_zero;
using Mask = unsigned;

struct Stats {
    long long cases = 0, leaves = 0, rows = 0, total = 0, passed = 0;
};

struct Search {
    int n, v, budget;
    Mask labels[10]{}, row[6]{}, later[11]{}, adj[10]{};
    int q[10]{}, load[10]{}, need[6]{};
    Stats& stats;
    bool prune, two_floors;

    Search(int p, const int groups[], const Mask positive[], Mask spare, int index,
           Stats& counts, bool fast, bool weak)
        : v(index), stats(counts), prune(fast), two_floors(weak) {
        int z = 32-p;
        assert(0 <= v && v <= z);
        n = z + (v == z);
        std::copy_n(positive,z,labels);
        if (v == z) labels[v] = spare;
        assert(labels[v] == spare && popcount(spare) <= 2);
        int b = 0;
        for (int i=0; i<n; ++i) {
            q[i] = std::max(0,popcount(labels[i])-1) + (i == v);
            assert(q[i] == 1 || q[i] == 2);
            b += q[i] == 2;
            for (int j=i+1; j<n; ++j)
                if (!(labels[i] & labels[j])) later[i] |= 1u<<j;
        }
        assert(n+b == 10);
        budget = 22-4*b;

        int length[6]{};
        for (int a=0; a<6; ++a) {
            for (int i=0; i<n; ++i)
                if (labels[i]>>a&1) row[a] |= 1u<<i;
            int high = groups[a] - (spare == (1u<<a));
            length[a] = high + popcount(row[a]);
            assert(6 <= length[a] && length[a] <= 8);
            need[a] = 2 + !(spare>>a&1) - 8*length[a] - 2*high;
            for (Mask r=row[a]; r; r&=r-1) need[a] += q[countr_zero(r)];
        }
        assert(std::accumulate(length,length+6,0) == 41);
        constexpr int gain[] = {4,2,3,3,2,1,1};
        for (int a=0; a<6; ++a) for (int j=0; j<a; ++j) {
            int order = 38-length[a]-length[j]+popcount(row[a]&row[j]);
            assert(22 <= order && order <= 28);
            assert(order != 25 || std::min(length[a],length[j]) <= 7);
            int price = 10+gain[order-22]-int(((row[a]|row[j])>>v)&1);
            need[a] += price;
            need[j] += price;
        }
        ++stats.cases;
    }

    int deficit(int a) const {
        int x = need[a];
        for (Mask r=row[a]; r; r&=r-1) x -= load[countr_zero(r)];
        return x;
    }

    void finish(int excess) {
        ++stats.leaves;
        int sum = 0, required = 0;
        for (int a=0; a<6; ++a) {
            int x = deficit(a);
            sum += x;
            required += std::max(0,x);
        }
        if (required > excess) return;
        ++stats.rows;
        if (labels[v] && sum+6+load[v] > excess) return;
        ++stats.total;
        // For each six separately, every disjoint label with no witness
        // here needs a common neighbor of degree eight. Seeing the six
        // consumes two units and each further target one or more.
        bool ok = true;
        for (int i=0; i<n; ++i) if (q[i] == 2) {
            int missing = 0;
            for (int j=0; j<n; ++j)
                if (i != j && !(labels[i]&labels[j]) &&
                    !(adj[i]>>j&1) && !(adj[i]&adj[j])) ++missing;
            if (missing > excess) ok = false;
        }
        stats.passed += ok;
        std::cout << "candidate " << v << ' ' << excess;
        for (int i=0; i<n; ++i) std::cout << ' ' << labels[i] << ' ' << adj[i];
        std::cout << '\n';
    }

    bool unpaid(int i) const {
        return !adj[i] && (!two_floors || q[i] == 1);
    }

    void visit(int i, Mask pool, int left) {
        if (i == n) return finish(left);
        if (unpaid(i) && !pool) return;
        int isolated = 0;
        for (int j=i; j<n; ++j) isolated += unpaid(j);
        if (isolated > left) return;
        if (prune && adj[i]) {
            // Reserve one unit at each remaining unpaid vertex outside row a.
            // All other units could contribute to this row or its excess.
            for (int a=0; a<6; ++a) if (need[a] > 0) {
                int required = deficit(a) + isolated;
                for (Mask r=row[a]; r; r&=r-1) required -= unpaid(countr_zero(r));
                if (required > left) return;
            }
        }
        if (!unpaid(i)) visit(i+1,later[i+1],left);
        while (pool) {
            int j = countr_zero(pool);
            pool &= pool-1;
            if (q[i]+q[j] > left || (adj[i]&adj[j])) continue;
            if (popcount(adj[i]) == 8-q[i] || popcount(adj[j]) == 8-q[j]) continue;
            adj[i] |= 1u<<j; adj[j] |= 1u<<i;
            load[i] += q[j]; load[j] += q[i];
            visit(i,pool,left-q[i]-q[j]);
            load[i] -= q[j]; load[j] -= q[i];
            adj[i] ^= 1u<<j; adj[j] ^= 1u<<i;
        }
    }
};
}

int main(int argc, char** argv) {
    bool full = false, weak = false;
    for (int i=1; i<argc; ++i) {
        if (std::string(argv[i]) == "--full" && !full) full = true;
        else if (std::string(argv[i]) == "--two-floors" && !weak) weak = true;
        else return 2;
    }
    int p, groups[6];
    Mask positive[9]{};
    Stats stats[2][3]{};
    while (std::cin >> p) {
        assert(p == 23 || p == 24);
        for (int& g : groups) std::cin >> g;
        int z = 32-p;
        for (int i=0; i<z; ++i) std::cin >> positive[i];
        assert(std::cin);
        auto consider = [&](Mask spare, int v) {
            Search s(p,groups,positive,spare,v,stats[p-23][popcount(spare)],!full,weak);
            s.visit(0,s.later[0],s.budget);
        };
        consider(0,z);
        for (int a=0; a<6; ++a) if (groups[a]) consider(1u<<a,z);
        for (int i=0; i<z; ++i) if (popcount(positive[i]) == 2) consider(positive[i],i);
    }
    assert(std::cin.eof());
    for (int j=0; j<2; ++j) for (int k=0; k<3; ++k) {
        auto c = stats[j][k];
        std::cout << "counts " << 23+j << ' ' << k << ' ' << c.cases << ' ' << c.leaves
                  << ' ' << c.rows << ' ' << c.total << ' ' << c.passed << '\n';
    }
}
