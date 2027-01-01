// Enumerate maximal completions without tabulating all subsets of the core.
// Preserve repeated rows and all ties. See shrink113.cpp for the exact budget.
#define SHRINK_ONLY
#include "shrink113.cpp"

namespace {
struct LocalAlpha {
    static inline thread_local unsigned version=0;
    static inline thread_local std::vector<unsigned> cache = std::vector<unsigned>(1<<21);

    const Mask* g;
    explicit LocalAlpha(unsigned) {}
    void init(const Graph& core) { g=core.data(); version+=8; assert(version); }
    // Pivot v. A maximal independent set contains v or a neighbor of v.
    int operator[](Mask pool) const {
        if(!pool) return 0;
        if(cache[pool]>=version) return cache[pool]-version;
        Mask key=pool;
        int best=0;
        for(Mask r=pool & (g[first(pool)] | (pool & -pool)); r; r&=r-1) {
            pool ^= r & -r;
            best=std::max(best,1+(*this)[pool & ~g[first(r)]]);
            if(best>=size(pool)) break;
        }
        cache[key]=version+best;
        return best;
    }
};

struct Complete {
    static constexpr int limit=512;
    using Bits=std::array<Word,limit/64>;
    Shrink<LocalAlpha>& s;
    int n=0, words;
    Mask rows[limit], chosen[7], left[8][128];
    Bits links[limit];

    void generate(Mask selected,Mask avail,Mask excluded) {
        if(!avail) {
            if(!excluded) {
                assert(size(selected)<=6 && n<limit);
                rows[n++]=selected;
            }
            return;
        }
        int x=first(avail|excluded);
        for(Mask r=avail & (s.g[x]|(1u<<x));r;r&=r-1) {
            Mask bit=r & -r, adj=s.g[first(r)];
            avail^=bit;
            generate(selected|bit,avail&~adj,excluded&~adj);
            excluded|=bit;
        }
    }

    // Existing subsets and subsets of size at most two already pass.
    bool extend(int h,Mask row) {
        int high=1<<h;
        for(int i=high-1;i>=0;--i) {
            Mask pool=left[h][i], next=pool & ~row;
            if(size(i)>=2 && size(i)+size(next)>6 && size(i)+s.alpha[next]>6)
                return false;
            left[h+1][i]=pool;
            left[h+1][i+high]=next;
        }
        return true;
    }

    void visit(const Bits& allowed,int start,int h) {
        for(int w=start;w<words;++w) for(Word r=allowed[w];r;r&=r-1) {
            int i=64*w+first(r);
            Bits next;
            if(h+1<s.d) {
                Word any=0;
                for(int j=w;j<words;++j)
                    any|=(next[j]=allowed[j] & links[i][j]);
                if(!any) continue;
            }
            if(!extend(h,rows[i])) continue;
            chosen[h]=rows[i];
            if(h+1==s.d) s.start(chosen);
            else visit(next,w,h+1);
        }
    }

    explicit Complete(Shrink<LocalAlpha>& shrink) : s(shrink) {
        generate(0,s.full,0);
        words=(n+63)/64;
        Bits all{}, at[21]{};
        for(int i=n-1;i>=0;--i) {
            Word bit=Word(1)<<(i%64);
            all[i/64]|=bit;
            links[i]=all; // includes the diagonal until a missed six forbids it
            for(Mask r=rows[i];r;r&=r-1) at[first(r)][i/64]|=bit;
        }
        for(int i=0;i<n;++i) if(size(rows[i])==6) {
            Bits miss=all;
            for(Mask r=rows[i];r;r&=r-1) {
                const auto& column=at[first(r)];
                for(int w=0;w<words;++w) miss[w]&=~column[w];
            }
            for(int w=0;w<words;++w) for(Word r=miss[w];r;r&=r-1) {
                auto& link=links[64*w+first(r)];
                for(int j=w;j<words;++j) link[j]&=~miss[j];
            }
        }
        left[0][0]=s.full;
        visit(all,0,0);
    }
};
}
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
                Shrink<LocalAlpha> s(cores[i],c,local);
                Complete maximal(s);
            }
            #pragma omp critical
            t.add(local);
        }
        std::cout<<q<<' '<<c<<' '<<n<<' '<<t.maximal<<' '<<t.within<<' '<<t.lists<<' '<<t.minima<<' '<<t.candidates
                 <<' '<<t.five<<' '<<t.pairs<<' '<<t.degrees<<' '<<t.quiet<<' '<<t.passed<<std::endl;
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
