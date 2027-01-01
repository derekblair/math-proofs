// 26/76. Restore minimum roots, test seven spokes back to order 34,
// and independently count independent quadruples leaving <= 2 blanks.
#define RESTORE_ONLY
#include "replay74.cpp"
#include <omp.h>

namespace {
constexpr Mask full = (1u<<26)-1;
struct Stats {
    long long lists = 0, roots = 0, places[3]{}, packs = 0, passed = 0;

    void merge(const Stats& o) {
        lists += o.lists;
        roots += o.roots;
        for (int i=0; i<3; ++i) places[i] += o.places[i];
        packs += o.packs;
        passed += o.passed;
    }
};

struct Check {
    const Graph& g;
    Stats& stats;
    static constexpr int limit = 1536;
    using Set = std::array<Word,limit/64>;
    Mask rows[limit], chosen[7];
    Set partners[limit];
    int n = 0;

    template<int left>
    void marks(Mask pool, Mask covered, Mask selected) {
        while (pool) {
            int x = first(pool);
            pool &= pool-1;
            Mask next = covered | g[x];
            if constexpr (left == 1) {
                int t = 22-size(next);
                assert(t>=0);
                if (t<=2) {
                    ++stats.places[t];
                    #pragma omp critical(trace108)
                    {
                        std::cerr << "marks ";
                        for (auto r : g) std::cerr << r << ' ';
                        std::cerr << (selected | (1u<<x)) << '\n';
                    }
                }
            } else if (size(next)+7*(left-1)>=20) {
                marks<left-1>(pool & ~g[x],next,selected | (1u<<x));
            }
        }
    }

    void maximal(Mask s, Mask avail, Mask seen) {
        if (!avail) {
            if (!seen) {
                assert(n<limit && size(s)<=7);
                rows[n++] = s;
            }
            return;
        }
        int x = first(avail | seen);
        for (Mask r=avail & (g[x] | (1u<<x)); r; r &= r-1) {
            Mask bit = r & -r, adj = g[first(r)];
            avail ^= bit;
            maximal(s | bit, avail & ~adj, seen & ~adj);
            seen |= bit;
        }
    }

    bool independent(Mask pool, int k) const {
        if (k==0) return true;
        while (size(pool)>=k) {
            int x = first(pool);
            pool &= pool-1;
            if (independent(pool & ~g[x],k-1)) return true;
        }
        return false;
    }

    // Even after enlargement no j chosen neighbors may miss a common
    // independent set of size 9-j. The pair test handles j=2.
    bool accepts() const {
        for (Mask s=127; s; --s) if (size(s)>=3) {
            Mask avail = full;
            for (Mask t=s; t; t &= t-1) avail &= ~chosen[first(t)];
            if (independent(avail,9-size(s))) return false;
        }
        return true;
    }

    void visit(const Set& pool, int start, int end, int used) {
        for (int w=start; w<end; ++w)
            for (Word r=pool[w]; r; r &= r-1) {
                int i = 64*w+first(r);
                chosen[used] = rows[i];
                if (used==6) {
                    ++stats.packs;
                    if (accepts()) {
                        ++stats.passed;
                        #pragma omp critical(trace108)
                        {
                            for (auto x : g) std::cerr << x << ' ';
                            for (auto x : chosen) std::cerr << x << ' ';
                            std::cerr << '\n';
                        }
                    }
                    continue;
                }
                Set next;
                int count = 0;
                for (int j=w; j<end; ++j) {
                    next[j] = pool[j] & partners[i][j];
                    count += __builtin_popcountll(next[j]);
                }
                if (count+used>=6) visit(next,w,end,used+1);
            }
    }

    void run() {
        marks<4>(full,0,0);
        maximal(0,full,0);
        int words = (n+63)/64;
        Set all{}, at[26]{};
        for (int i=n-1; i>=0; --i) {
            partners[i] = all;
            all[i/64] |= Word(1)<<(i%64);
            for (Mask m=rows[i]; m; m &= m-1) at[first(m)][i/64] |= Word(1)<<(i%64);
        }
        // Two identical enlarged rows cover at most seven vertices.
        // Outside the two closed neighborhoods in Q this would leave
        // at least 31-7 = 24 vertices of independence cap six.
        for (int i=0; i<n; ++i) if (size(rows[i])==7) {
            Set miss = all;
            for (Mask m=rows[i]; m; m &= m-1) {
                const Set& col = at[first(m)];
                for (int w=0; w<words; ++w) miss[w] &= ~col[w];
            }
            for (int w=0; w<words; ++w)
                for (Word r=miss[w]; r; r &= r-1) {
                    auto& row = partners[64*w+first(r)];
                    for (int j=w; j<words; ++j) row[j] &= ~miss[j];
                }
        }
        visit(all,0,words,0);
    }
};

void restore(const Graph& core, int c, Stats& stats) {
    int q = core.size(), d = 25-q, score = 2*c+2*d*d-10*d;
    assert(18<=q && q<=20 && 26*score<=16*152);
    int mass = 0;
    for (int i=0; i<q; ++i) {
        assert(core[i]<(1u<<q) && !(core[i]>>i&1));
        mass += size(core[i]);
        for (int j=0; j<i; ++j) {
            assert((core[i]>>j&1)==(core[j]>>i&1));
            if (core[i]>>j&1) assert(!(core[i]&core[j]));
        }
    }
    assert(mass==2*c);
    Graph g(26);
    Extensions search(core,6,d,76-c-d,[&](const Mask* rows) {
        ++stats.lists;
        std::copy(core.begin(),core.end(),g.begin());
        g[25] = ((1u<<d)-1)<<q;
        for (int j=0; j<d; ++j) {
            g[q+j] = rows[j] | (1u<<25);
            for (Mask r=rows[j]; r; r &= r-1) g[first(r)] |= 1u<<(q+j);
        }
        for (Mask row : g) {
            int deg = size(row), left = 76;
            for (Mask r=row; r; r &= r-1) left -= size(g[first(r)]);
            if (2*left+2*deg*deg-10*deg<score) return;
        }
        ++stats.roots;
        Check check{g,stats,{},{},{}};
        check.run();
    });
}
}

int main() {
    int q,c,n;
    std::ios::sync_with_stdio(false);
    std::cout << "order edges cores lists minima blank0 blank1 blank2 packs extended\n";
    while (std::cin >> q >> c >> n) {
        assert(n>0 && q>=18 && q<=20);
        std::vector<Graph> cores(n,Graph(q));
        for (auto& g : cores) for (Mask& x : g) std::cin >> x;
        assert(std::cin);
        Stats stats;
        #pragma omp parallel
        {
            Stats part;
            #pragma omp for schedule(dynamic)
            for (int i=0; i<n; ++i) restore(cores[i],c,part);
            #pragma omp critical
            stats.merge(part);
        }
        std::cout << q << ' ' << c << ' ' << n << ' ' << stats.lists << ' ' << stats.roots;
        for (auto x : stats.places) std::cout << ' ' << x;
        std::cout << ' ' << stats.packs << ' ' << stats.passed << std::endl;
    }
    return std::cin.eof() && std::cout && std::cerr ? 0 : 1;
}
