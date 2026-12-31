// Read the packed intervals extracted from the generated source.
// Reconstruct every list from the slot codes, without backtracking
// over numberings, and compare counts per branch with the forward pass.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned;
using Graph = std::array<Mask,25>;
using Rows = std::array<Mask,6>;
int pop(Mask m) { return __builtin_popcount(m); }

bool has(const Graph& g, Mask pool, int need) {
    while (pop(pool)>=need) {
        if (need==1) return true;
        int i=__builtin_ctz(pool);
        pool &= pool-1;
        if (has(g,pool & ~g[i],need-1)) return true;
    }
    return false;
}

Graph read(int n,int e) {
    Graph g{};
    int mass=0;
    for (int i=0; i<n; ++i) {
        std::cin >> g[i];
        assert(std::cin && g[i]<(1u<<n) && !(g[i]>>i&1));
        for (int j=0; j<i; ++j) {
            assert((g[i]>>j&1)==(g[j]>>i&1));
            if (g[i]>>j&1) assert(!(g[i]&g[j]));
        }
        mass+=pop(g[i]);
    }
    assert(mass==2*e);
    return g;
}

// Read bits from the right end of the numeral, including the local
// ten-bit index. At order 25 the whole integer can exceed 128 bits.
struct Numeral {
    std::string digits;
    unsigned bits=0;
    int left=0;
    int get(int n) {
        while (left<n && !digits.empty()) {
            char c=digits.back();
            digits.pop_back();
            assert(('0'<=c && c<='9') || ('a'<=c && c<='f'));
            bits |= unsigned(c<='9' ? c-'0' : c-'a'+10)<<left;
            left+=4;
        }
        int value=bits & ((1u<<n)-1);
        bits>>=n;
        left=std::max(0,left-n);
        return value;
    }
};

Rows recover(const Graph& core, const Graph& target, Numeral& code,
             int n, int e, int a, int q, int c) {
    Graph slot{}, g{};
    Mask used=0;
    for (int i=0; i<n; ++i) {
        unsigned z=code.get(5);
        assert(z<unsigned(n) && !(used>>z&1));
        used|=1u<<z;
        slot[i]=z;
    }
    assert(code.digits.empty() && !code.bits);
    for (int i=0; i<n; ++i)
        for (Mask m=target[i]; m; m&=m-1)
            g[slot[i]]|=1u<<slot[__builtin_ctz(m)];
    int d=n-1-q;
    Mask inner=(1u<<q)-1, root=1u<<(n-1);
    assert(g[n-1]==root-1-inner);
    for (int i=0; i<q; ++i) assert((g[i]&inner)==core[i]);
    Rows rows{};
    for (int i=0; i<d; ++i) {
        assert((g[q+i]&~inner)==root);
        rows[i]=g[q+i]&inner;
        if (i) assert(std::make_pair(pop(rows[i-1]),rows[i-1])<=std::make_pair(pop(rows[i]),rows[i]));
    }
    for (int i=0; i<n; ++i) {
        int deg=pop(g[i]), sum=0;
        for (Mask m=g[i]; m; m&=m-1) sum+=pop(g[__builtin_ctz(m)]);
        assert(2*c+2*d*d+a*deg+2*sum<=2*e+2*deg*deg+a*d);
    }
    return rows;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    for (int n : {19,25}) {
        int e=n==19 ? 40 : 67, k=n==19 ? 5 : 6;
        int count=n==19 ? 172534 : 613285;
        std::vector<Graph> targets(count);
        std::vector<bool> used(count);
        for (auto& g : targets) {
            g=read(n,e);
            assert(!has(g,(1u<<n)-1,k+2));
        }
        int total=0, sources=0, bands=0;
        for (int branch=0; branch<(n==19 ? 9 : 10); ++branch) {
            int q,c,num,expected;
            std::cin>>q>>c>>num>>expected;
            assert(std::cin && q>=n-7 && q<n-2 && num>0);
            int got=0;
            for (int i=0; i<num; ++i) {
                auto core=read(q,c);
                std::uint64_t lo=0, hi=0;
                bool first=true;
                Rows prev{};
                do {
                    ++bands;
                    int width, size;
                    lo=hi; std::uint64_t start; std::cin>>start>>hi>>width; assert(lo==start);
                    assert(std::cin && (!hi || lo<hi) && 0<=width && width<=1024);
                    std::vector<int> local(width);
                    for (int& id : local) {
                        std::cin>>id;
                        assert(std::cin && id>=0 && id<count);
                    }
                    std::cin>>size;
                    assert(std::cin && size>=0);
                    for (int j=0; j<size; ++j) {
                        Numeral code;
                        std::cin>>code.digits;
                        assert(std::cin);
                        int id=local.at(code.get(10));
                        used[id]=true;
                        Rows now=recover(core,targets[id],code,n,e,k,q,c);
                        auto key=(std::uint64_t(now[0])<<21)+now[1];
                        assert(key>=lo && (!hi || key<hi));
                        assert(first || prev<now);
                        first=false;
                        prev=now;
                        ++got;
                    }
                } while (hi);
            }
            assert(got==expected);
            sources+=num;
            total+=got;
            std::cout<<q<<'/'<<c<<" decoded "<<got<<std::endl;
        }
        assert(std::all_of(used.begin(),used.end(),[](bool x){return x;}));
        assert(total==(n==19 ? 964629 : 1781901));
        std::cout<<n<<" sources "<<sources<<" intervals "<<bands
                 <<" lists "<<total<<" targets "<<count<<std::endl;
    }
    assert((std::cin>>std::ws).eof());
}
