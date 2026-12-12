// Exact stream of all positive 3-full integers up to X (unsigned 128-bit).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <numeric>

using U = __uint128_t;
using I = uint64_t;
std::string str(U x) {
    if (!x) return "0";
    std::string s;
    while (x) { s.push_back('0'+x%10); x/=10; }
    std::reverse(s.begin(),s.end());
    return s;
}
int bucket(U x) {
    I hi=x>>64, lo=x;
    return hi ? 128-__builtin_clzll(hi) : lo ? 64-__builtin_clzll(lo) : 0;
}
struct Entry { U n, a; I x; };
struct Heap {
    U last=0; std::array<std::vector<Entry>,129> Q; size_t size=0;
    void push(Entry e) {
        assert(e.n>=last);
        Q[bucket(e.n^last)].push_back(e);
        ++size;
    }
    Entry pop() {
        assert(size);
        if (Q[0].empty()) {
            int i=1;
            while (Q[i].empty()) ++i;
            last=std::min_element(Q[i].begin(),Q[i].end(),[](Entry a,Entry b){return a.n<b.n;})->n;
            for (Entry e: Q[i]) {
                int j=bucket(e.n^last); assert(j<i);
                Q[j].push_back(e);
            }
            Q[i].clear();
        }
        Entry e=Q[0].back(); Q[0].pop_back(); --size; return e;
    }
};
U fourth(I a) { return U(a)*a*a*a; }
U fifth(I a) { return fourth(a)*a; }
struct Summary { I kernels=0, count=0, consecutive=0; U last=0; };
Summary scan(U limit, std::vector<unsigned>* stream=nullptr) {
    unsigned cap=0;
    while (fourth(cap+1)<=limit) ++cap;
    std::vector<bool> sf(cap+1,true);
    for (I p=2;p*p<=cap;++p) {
        I sq=p*p;
        for(I b=sq;b<=cap;b+=sq) sf[b]=false;
    }
    Heap H; Summary S;
    for (I c=1;fifth(c)<=limit;++c) if (sf[c]) {
        U v=fifth(c);
        for (I b=1;fourth(b)<=limit/v;++b) if (sf[b] && std::gcd(b,c)==1) {
            U a=fourth(b)*v;
            H.push({a,a,1});
            ++S.kernels;
        }
    }
    while (H.size) {
        Entry e=H.pop();
        assert(S.last<e.n);
        if (S.last && S.last+1==e.n) {
            ++S.consecutive;
            std::cout<<"consecutive "<<str(S.last)<<' '<<str(e.n)<<'\n';
        }
        S.last=e.n; ++S.count;
        if (stream) stream->push_back(e.n);
        ++e.x; U val=e.a*e.x*e.x*e.x;
        if (val<=limit) { e.n=val; H.push(e); }
    }
    return S;
}
bool full3(unsigned n) {
    for (unsigned p=2;p*p<=n;++p) if(n%p==0) {
        unsigned a=0;
        do { n/=p; ++a; } while(n%p==0);
        if(a<3) return false;
    }
    return n==1;
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    std::string s(argv[1]); U limit=0;
    if(s.size()>30||s.empty()) return 2;
    for(char c:s) { if(c<'0'||c>'9') return 2; limit=limit*10+(c-'0'); }
    std::vector<unsigned> explicit_values;
    scan(1000000,&explicit_values);
    std::vector<unsigned> ctrl;
    for(unsigned n=1;n<=1000000;++n) if(full3(n)) ctrl.push_back(n);
    assert(explicit_values==ctrl);
    auto r=scan(limit);
    std::cout << "X="<<str(limit)<<" kernels="<<r.kernels<<" total="<<r.count<<" pairs="<<r.consecutive<<" last="<<str(r.last)<<"\n";
}
