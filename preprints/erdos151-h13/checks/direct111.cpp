// Second 26/77 search for 18/30 and 18/31. Share only the 18-to-26
// restoration. Generate the sixes and sevens by increasing subsets, and
// build the compatibility graph by testing masks of missed sevens.
#define RESTORE_ONLY
#include "replay74.cpp"
#include <bitset>

namespace {
struct Check {
    const Graph& g;
    std::vector<Mask> six,seven;
    std::vector<std::vector<int>> partners;
    Mask full=0;
    Mask selected[5];
    Word lists=0, minima=0, five=0, pairs=0, degrees=0, uniform=0;

    explicit Check(const Graph& x): g(x) {}

    void subsets(Mask s,Mask pool) {
        if (size(s)==6) six.push_back(s);
        if (size(s)==7) {
            assert(!pool);
            seven.push_back(s);
            return;
        }
        while (size(s)+size(pool)>=6 && pool) {
            int u=first(pool);
            pool&=pool-1;
            subsets(s | (1u<<u),pool & ~g[u]);
        }
    }

    void finish() {
        ++five;
        int deg[26];
        Mask avoid=0;
        for (int i=0;i<26;++i) {
            deg[i]=size(g[i]);
            for (auto r:selected) deg[i]+=r>>i & 1;
            if (deg[i]>8 || deg[i]<5) return;
            if (deg[i]==8) avoid|=1u<<i;
        }
        std::vector<Mask> candidates;
        for (auto a:six) {
            if (a & avoid) continue;
            bool ok=true;
            for (auto t:seven) if (!(a&t)) {
                for (auto r:selected) if (!(t&r)) ok=false;
                if (!ok) break;
            }
            if (ok) candidates.push_back(a);
        }
        for (auto a:candidates) for (auto b:candidates) if (a<b) {
            if (std::any_of(seven.begin(),seven.end(),[&](Mask v){return !(v&(a|b));})) continue;
            ++pairs;
            Mask low=0;
            bool ok=true;
            for (int i=0;i<26;++i) {
                int d=deg[i]+(a>>i&1)+(b>>i&1);
                if (d==7) low|=1u<<i;
                else if (d!=8) ok=false;
            }
            if (!ok) continue;
            ++degrees;
            assert(size(low)==7);
            int good=(size(a&low)==1)+(size(b&low)==1);
            for (auto r:selected) good+=size(r&low)==1;
            if (good==7) ++uniform;
        }
    }

    void choose(const std::vector<int>& pool,int k,Mask forbidden) {
        for (auto i:pool) {
            Mask a=seven[i];
            if (a&forbidden) continue;
            selected[k]=a;
            if (k==4) {finish(); continue;}
            std::vector<int> rest;
            for (auto j:partners[i])
                if (std::binary_search(pool.begin(),pool.end(),j)) rest.push_back(j);
            if (int(rest.size())>=4-k) choose(rest,k+1,forbidden|(full&a));
        }
    }

    void run(int bound) {
        ++lists;
        for (int i=0;i<26;++i) {
            int s=154+2*size(g[i])*(size(g[i])-5);
            for (int j=0;j<26;++j) if (g[i]>>j&1) s-=2*size(g[j]);
            if (s<bound) return;
        }
        ++minima;
        full=0;
        for (int i=0;i<26;++i) if (size(g[i])==7) full|=1u<<i;
        six.clear(); seven.clear();
        subsets(0,(1u<<26)-1);
        int n=seven.size();
        assert(n<=1536);
        std::vector<std::bitset<1536>> missed(n);
        for (int i=0;i<n;++i) for (int j=0;j<n;++j)
            if (!(seven[i]&seven[j])) missed[i].set(j);
        std::vector<int> all;
        partners.assign(n,{});
        for (int i=0;i<n;++i) {
            all.push_back(i);
            for (int j=i+1;j<n;++j)
                if ((missed[i]&missed[j]).none()) partners[i].push_back(j);
        }
        choose(all,0,0);
    }
};
}

int main() {
    int q,c,n;
    for (int e:{30,31}) {
        std::cin>>q>>c>>n;
        assert(std::cin && q==18 && c==e && n==(e==30?1:15));
        Graph g(26);
        Check check(g);
        for (int i=0;i<n;++i) {
            Graph core(q);
            for (auto& a:core) std::cin>>a;
            assert(std::cin);
            Extensions restore(core,6,7,70-c,[&](const Mask* rows) {
                std::copy(core.begin(),core.end(),g.begin());
                g[25]=0;
                for (int j=0;j<7;++j) {
                    int y=18+j;
                    g[25]|=1u<<y;
                    g[y]=rows[j]|(1u<<25);
                    for (int z=0;z<18;++z) if (rows[j]>>z&1) g[z]|=1u<<y;
                }
                check.run(2*c+28);
            });
        }
        std::cout<<"direct q c lists minima five pairs degrees uniform "
            <<q<<' '<<c<<' '<<check.lists<<' '<<check.minima<<' '<<check.five<<' '
            <<check.pairs<<' '<<check.degrees<<' '<<check.uniform<<std::endl;
    }
}
