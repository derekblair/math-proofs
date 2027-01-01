// Restore 26/77 by shrinking maximal independent rows of a cap-six core.
// A consistent greedy completion and an ordering within equal maximal
// rows count each unordered list of actual rows exactly once.
#include <type_traits>
#define main original111
#include "quiet111.cpp"
#undef main

namespace {
#include "prune113.hpp"

struct Counts113 : Counts {
    Word maximal=0, within=0, candidates=0;
    void add(const Counts113& t) {
        maximal+=t.maximal; within+=t.within; candidates+=t.candidates;
        Counts::add(t);
    }
};

template<class Table=std::vector<unsigned char>>
struct Shrink {
    const Graph& g;
    Counts113& count;
    const int q, d, c;
    const Mask full, all;
    Mask rows[7], missed[128], hits[21], completed[7];
    Table alpha;

    Shrink(const Graph& core,int edges,Counts113& totals):
        g(core),count(totals),q(g.size()),d(25-q),c(edges),
        full((1u<<q)-1),all((1u<<d)-1),alpha(1u<<q) {
        assert(18<=q && q<=21 && 26*(2*c+2*d*d-10*d)<=16*154);
        int mass=0;
        for(int i=0;i<q;++i) {
            assert(!(g[i]&~full) && !(g[i]>>i&1));
            mass+=size(g[i]);
            for(int j=0;j<i;++j) {
                assert((g[i]>>j&1)==(g[j]>>i&1));
                if(g[i]>>j&1) assert(!(g[i]&g[j]));
            }
        }
        assert(mass==2*c);
        if constexpr(std::is_same_v<Table,std::vector<unsigned char>>) {
            for(Mask s=1;s<=full;++s) {
                Mask r=s&(s-1);
                alpha[s]=std::max<int>(alpha[r],1+alpha[r&~g[first(s)]]);
                assert(alpha[s]<=6);
            }
        } else alpha.init(g);
    }

    void score() {
        ++count.lists;
        int deg[26];
        for(int i=0;i<q;++i) deg[i]=size(g[i])+size(hits[i]);
        for(int i=0;i<d;++i) deg[q+i]=size(rows[i])+1;
        deg[25]=d;
        const int target=c+d*d-5*d;
        for(int i=0;i<25;++i) {
            int left=77;
            if(i<q) {
                for(Mask m=g[i];m;m&=m-1) left-=deg[first(m)];
                for(Mask m=hits[i];m;m&=m-1) left-=deg[q+first(m)];
            } else {
                for(Mask m=rows[i-q];m;m&=m-1) left-=deg[first(m)];
                left-=d;
            }
            if(left+deg[i]*(deg[i]-5)<target) return;
        }
        ++count.minima;
        Graph graph(26);
        for(int i=0;i<q;++i) graph[i]=g[i]|(hits[i]<<q);
        for(int i=0;i<d;++i) graph[q+i]=rows[i]|(1u<<25);
        graph[25]=all<<q;
        // For 18/33 run the original outer test on every minimum.
        if(!(q==18 && c==33) && !Filter113(graph).possible()) return;
        ++count.candidates;
        Search search(graph,count);
        search.run();
    }

    // In a greedy scan from 0 to q-1 an outsider z must be blocked by
    // an earlier element of M or by one of the retained elements of M.
    // The only newly endangered outsiders are neighbors of the deletion.
    bool canonical(Mask M,Mask kept,int y) const {
        for(Mask t=g[y];t;t&=t-1) {
            Mask earlier=(t&-t)-1;
            if(!(g[first(t)] & (kept|(M&earlier)))) return false;
        }
        return true;
    }

    // Deletions in lexicographic order (row, vertex). A row may shrink
    // repeatedly but cannot fall below the preceding copy of its completion.
    void visit(int start,Mask eligible,int budget) {
        for(int i=start;i<d;++i) {
            Mask row=rows[i], flag=1u<<i;
            for(Mask t=row&eligible;t;t&=t-1) {
                int y=first(t);
                Mask bit=1u<<y, next=row^bit;
                if(i && completed[i]==completed[i-1] && next<rows[i-1]) break;
                // Only subsets containing row i and no other hit on y
                // now miss y. Test independent sets containing y.
                Mask available=all^hits[y];
                bool ok=true;
                for(Mask u=available;;u=(u-1)&available) {
                    Mask j=u|flag;
                    if(size(j)+alpha[missed[j]&~g[y]]>=7) { ok=false; break; }
                    if(!u) break;
                }
                if(!ok || !canonical(completed[i],next,y)) continue;
                rows[i]=next;
                hits[y]^=flag;
                if(budget==1) score();
                else {
                    for(Mask u=available;;u=(u-1)&available) {
                        missed[u|flag]|=bit;
                        if(!u) break;
                    }
                    visit(i,t&(t-1),budget-1);
                    for(Mask u=available;;u=(u-1)&available) {
                        missed[u|flag]^=bit;
                        if(!u) break;
                    }
                }
                hits[y]^=flag;
                rows[i]=row;
            }
            eligible=full;
        }
    }

    void start(const Mask* maximal) {
        // Extensions includes an empty sentinel even in maximal mode.
        if(!maximal[0]) return;
        ++count.maximal;
        int excess=c+d-77;
        for(int i=0;i<d;++i) {
            rows[i]=completed[i]=maximal[i];
            excess+=size(rows[i]);
        }
        if(excess<0) return;
        ++count.within;
        std::fill(hits,hits+q,0);
        for(int i=0;i<d;++i)
            for(Mask m=rows[i];m;m&=m-1) hits[first(m)]|=1u<<i;
        if(!excess) { score(); return; }
        missed[0]=full;
        for(Mask j=1;j<=all;++j)
            missed[j]=missed[j&(j-1)] & ~rows[first(j)];
        visit(0,full,excess);
    }
};
}

#ifndef SHRINK_ONLY
int main() {
    int q,c,n;
    std::ios::sync_with_stdio(false);
    std::cout<<"q c cores maximal within lists minima candidates five pairs degrees quiet passed\n";
    while(std::cin>>q>>c>>n) {
        assert(18<=q && q<=21 && n>0);
        std::vector<Graph> cores(n,Graph(q));
        for(auto& g:cores) for(auto& m:g) std::cin>>m;
        assert(std::cin);
        Counts113 t;
        #pragma omp parallel
        {
            Counts113 local;
            #pragma omp for schedule(dynamic)
            for(int i=0;i<n;++i) {
                Shrink<> s(cores[i],c,local);
                Extensions maximal(cores[i],6,25-q,-1,[&](const Mask* m){s.start(m);});
            }
            #pragma omp critical
            t.add(local);
        }
        std::cout<<q<<' '<<c<<' '<<n<<' '<<t.maximal<<' '<<t.within<<' '<<t.lists<<' '<<t.minima<<' '<<t.candidates
                 <<' '<<t.five<<' '<<t.pairs<<' '<<t.degrees<<' '<<t.quiet<<' '<<t.passed<<std::endl;
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
#endif
