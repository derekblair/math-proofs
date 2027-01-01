// A necessary condition on the outer 26-column graph. Grow both
// length-six rows greedily to maximal independent rows (size six or
// seven). Any two enlarged rows still meet every independent seven
// between them. §704 excludes equal enlarged rows since the original
// union would have size at most seven. Thus seek seven distinct rows
// including at least five sevens, with the pair restriction.
struct Filter113 {
    const Graph& g;
    static constexpr int limit=1536;
    using Bits=std::array<Word,limit/64>;
    Mask rows[limit];
    Bits links[limit];
    int n=0, sevens=0, words=0;

    explicit Filter113(const Graph& graph) : g(graph) {}

    void maximal(Mask row, Mask avail, Mask seen, int used) {
        if(!avail) {
            if(!seen && used>=6) {
                assert(n<limit && used<=7);
                rows[n]=row;
                if(used==7) std::swap(rows[n],rows[sevens++]);
                ++n;
            }
            return;
        }
        if(used+size(avail)<6) return;
        int x=first(avail|seen);
        for(Mask a=avail&(g[x]|(1u<<x));a;a&=a-1) {
            Mask bit=a&-a, adj=g[first(a)];
            avail^=bit;
            maximal(row|bit,avail&~adj,seen&~adj,used+1);
            seen|=bit;
        }
    }

    bool clique(const Bits& candidates,int start,int need) const {
        int end=need>2 ? (sevens+63)/64 : words;
        for(int w=start;w<end;++w) {
            for(Word a=candidates[w];a;a&=a-1) {
                int i=64*w+first(a);
                if(need>2 && i>=sevens) return false;
                Bits next;
                int count=0;
                for(int j=w;j<words;++j) {
                    next[j]=candidates[j]&links[i][j];
                    count+=__builtin_popcountll(next[j]);
                }
                if(count>=need-1 && (need==2 || clique(next,w,need-1))) return true;
            }
        }
        return false;
    }

    bool possible() {
        maximal(0,full,0,0);
        if(sevens<5 || n<7) return false;
        words=(n+63)/64;
        Bits all{}, hit[26]{};
        for(int i=n-1;i>=0;--i) {
            std::copy_n(all.begin(),words,links[i].begin());
            all[i/64]|=Word(1)<<(i%64);
            for(Mask t=rows[i];t;t&=t-1) hit[first(t)][i/64]|=Word(1)<<(i%64);
        }
        for(int i=0;i<sevens;++i) {
            Bits miss=all;
            for(Mask t=rows[i];t;t&=t-1) {
                const auto& col=hit[first(t)];
                for(int w=0;w<words;++w) miss[w]&=~col[w];
            }
            for(int w=0;w<words;++w) {
                for(Word a=miss[w];a;a&=a-1) {
                    auto& link=links[64*w+first(a)];
                    for(int j=w;j<words;++j) link[j]&=~miss[j];
                }
            }
        }
        return clique(all,0,7);
    }
};
