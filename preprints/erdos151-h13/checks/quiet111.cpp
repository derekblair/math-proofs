// Restore order 26 at 77 edges. A quiet seven at order 34 supplies
// five actual sevens and two sixes on this graph.
#define RESTORE_ONLY
#include "replay74.cpp"
#include <omp.h>

namespace {
constexpr Mask full = (1u<<26)-1;
struct Counts {
    Word lists=0, minima=0, five=0, pairs=0, degrees=0, quiet=0, passed=0;
    void add(const Counts& c) {
        lists+=c.lists; minima+=c.minima; five+=c.five; pairs+=c.pairs;
        degrees+=c.degrees; quiet+=c.quiet; passed+=c.passed;
    }
};

struct Search {
    const Graph& g;
    Counts& totals;
    static constexpr int limit=1536;
    using Bits=std::array<Word,limit/64>;
    Mask rows[limit], chosen[7], saturated;
    int n, words;
    Bits links[limit];

    Search(const Graph& graph,Counts& t) : g(graph), totals(t) {}

    // Independent sevens are maximal. Smaller maximal sets are unused.
    void maximal(Mask s, Mask avail, Mask seen, int left) {
        if (size(avail)<left) return;
        if (!left) {
            assert(!avail && !seen && n<limit);
            rows[n++]=s;
            return;
        }
        int x=first(avail|seen);
        for (Mask r=avail & (g[x]|(1u<<x)); r; r &= r-1) {
            Mask bit=r & -r, adj=g[first(r)];
            avail ^= bit;
            maximal(s|bit,avail & ~adj,seen & ~adj,left-1);
            seen |= bit;
        }
    }

    bool independent(Mask pool, int k) const {
        if (!k) return true;
        while (size(pool)>=k) {
            int i=first(pool);
            pool &= pool-1;
            if (independent(pool & ~g[i],k-1)) return true;
        }
        return false;
    }

    void finish(Mask a, Mask b) {
        ++totals.pairs;
        chosen[5]=a; chosen[6]=b;
        Mask low=0;
        for (int j=0;j<26;++j) {
            int d=size(g[j]);
            for (auto r:chosen) d+=(r>>j)&1;
            if (d<7 || d>8) return;
            if (d==7) low|=1u<<j;
        }
        assert(size(low)==7);
        ++totals.degrees;
        for (auto r:chosen) if (size(r & low)!=1) return;
        for (int j=0;j<26;++j)
            if (size(g[j] & low)+int((a>>j)&1)+int((b>>j)&1)<2) return;
        ++totals.quiet;
        for (Mask s=127;s;--s) {
            Mask pool=full;
            for (Mask t=s;t;t &= t-1) pool &= ~chosen[first(t)];
            if (independent(pool,9-size(s))) return;
        }
        ++totals.passed;
    }

    // Try actual sixes. Common missed sevens forbid a pair.
    void sixes() {
        ++totals.five;
        Mask allowed=full;
        for (int j=0;j<26;++j) {
            int d=size(g[j]);
            for (int i=0;i<5;++i) d+=(chosen[i]>>j)&1;
            if (d>8 || d<5) return;
            if (d==8) allowed ^= 1u<<j;
        }
        std::vector<Mask> must,possible;
        for (int i=0;i<n;++i)
            for (int j=0;j<5;++j) if (!(rows[i] & chosen[j])) {
                must.push_back(rows[i]);
                break;
            }
        auto visit=[&](auto&& self,Mask pool,int left,Mask r)->void {
            if (!left) {
                for (auto s:must) if (!(r&s)) return;
                for (auto a:possible)
                    if (!independent(full & ~(a|r),7)) finish(a,r);
                possible.push_back(r);
                return;
            }
            while (size(pool)>=left) {
                int i=first(pool);
                pool &= pool-1;
                self(self,pool & ~g[i],left-1,r|(1u<<i));
            }
        };
        visit(visit,allowed,6,0);
    }

    void visit(const Bits& pool, int start, int used, Mask covered) {
        for (int w=start;w<words;++w) for (Word r=pool[w];r;r &= r-1) {
            int i=64*w+first(r);
            if (rows[i] & covered & saturated) continue;
            chosen[used]=rows[i];
            if (used==4) { sixes(); continue; }
            Bits next;
            int count=0;
            for (int j=w;j<words;++j) {
                next[j]=pool[j] & links[i][j];
                count+=__builtin_popcountll(next[j]);
            }
            if (count+used>=4) visit(next,w,used+1,covered|rows[i]);
        }
    }

    void run() {
        n=0;
        maximal(0,full,0,7);
        saturated=0;
        for (int j=0;j<26;++j) if (size(g[j])==7) saturated|=1u<<j;
        words=(n+63)/64;
        Bits all{},at[26]{};
        for (int i=n-1;i>=0;--i) {
            links[i]=all;
            all[i/64]|=Word(1)<<(i%64);
            for (Mask m=rows[i];m;m &= m-1) at[first(m)][i/64]|=Word(1)<<(i%64);
        }
        // Erase the clique of rows missing any one seven. Identical
        // actual rows are already impossible by the union bound of §704.
        for (int i=0;i<n;++i) {
            Bits miss=all;
            for (Mask m=rows[i];m;m &= m-1) {
                const auto& a=at[first(m)];
                for (int w=0;w<words;++w) miss[w]&=~a[w];
            }
            for (int w=0;w<words;++w) for (Word r=miss[w];r;r &= r-1) {
                auto& adj=links[w*64+first(r)];
                for (int j=w;j<words;++j) adj[j]&=~miss[j];
            }
        }
        visit(all,0,0,0);
    }
};

void restore(const Graph& core,int c,Counts& t) {
    int q=core.size(), d=25-q, score=2*c+2*d*d-10*d, mass=0;
    assert(18<=q && q<=21 && 26*score<=16*154);
    for (int i=0;i<q;++i) {
        assert(core[i]<(1u<<q) && !(core[i]>>i&1));
        mass+=size(core[i]);
        for (int j=0;j<i;++j) {
            assert((core[i]>>j&1)==(core[j]>>i&1));
            if (core[i]>>j&1) assert(!(core[i] & core[j]));
        }
    }
    assert(mass==2*c);
    Graph g(26);
    Search search(g,t);
    Extensions exact(core,6,d,77-c-d,[&](const Mask* rows) {
        ++t.lists;
        std::copy(core.begin(),core.end(),g.begin());
        g[25]=((1u<<d)-1)<<q;
        for (int j=0;j<d;++j) {
            g[q+j]=rows[j] | (1u<<25);
            for (Mask r=rows[j];r;r &= r-1) g[first(r)] |= 1u<<(q+j);
        }
        for (Mask row:g) {
            int deg=size(row),left=77;
            for (Mask r=row;r;r &= r-1) left-=size(g[first(r)]);
            if (2*left+2*deg*deg-10*deg<score) return;
        }
        ++t.minima;
        search.run();
    });
}
}

int main() {
    int q,c,n;
    std::ios::sync_with_stdio(false);
    std::cout<<"q c cores lists minima five pairs degrees quiet passed\n";
    while (std::cin>>q>>c>>n) {
        assert(18<=q && q<=21 && n>0);
        std::vector<Graph> cores(n,Graph(q));
        for (auto& g:cores) for (auto& x:g) std::cin>>x;
        assert(std::cin);
        Counts t;
        #pragma omp parallel
        {
            Counts local;
            #pragma omp for schedule(dynamic)
            for (int i=0;i<n;++i) restore(cores[i],c,local);
            #pragma omp critical
            t.add(local);
        }
        std::cout<<q<<' '<<c<<' '<<n<<' '<<t.lists<<' '<<t.minima<<' '<<t.five<<' '
                 <<t.pairs<<' '<<t.degrees<<' '<<t.quiet<<' '<<t.passed<<std::endl;
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
