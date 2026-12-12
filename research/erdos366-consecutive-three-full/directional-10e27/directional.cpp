// Exact directional 3-full / 2-full census. Requires GCC/Clang 128-bit and GMP.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
#include <cassert>
#include <mutex>
#include <omp.h>
#include <gmpxx.h>

using U=__uint128_t;
using W=uint64_t;
using Z=mpz_class;
constexpr unsigned batch=2048;
static_assert(sizeof(unsigned long)==8);
Z as_z(U v) {
    unsigned long words[2]={(unsigned long)v,(unsigned long)(v>>64)};
    Z z; mpz_import(z.get_mpz_t(),2,-1,sizeof(words[0]),0,0,words); return z;
}
U as_u(const Z& v) {
    assert(v>=0 && mpz_sizeinbase(v.get_mpz_t(),2)<=128);
    unsigned long words[2]={}; size_t len;
    mpz_export(words,&len,-1,sizeof(words[0]),0,0,v.get_mpz_t());
    return U(words[0])+(U(words[1])<<64);
}
std::string str(U v) { return as_z(v).get_str(); }
U fourth(W x) { return U(x)*x*x*x; }
U fifth(W x) { return fourth(x)*x; }

template<unsigned p> inline bool good(U n) {
    unsigned r = n%(p*p);
    return !r || r%p;
}
// A 2-full value cannot have valuation exactly one at any prime.
bool wheel(U n) {
    return good<2>(n) && good<3>(n) && good<5>(n) && good<7>(n) &&
        good<11>(n) && good<13>(n) && good<17>(n) && good<19>(n) &&
        good<23>(n) && good<29>(n) && good<31>(n) && good<37>(n) &&
        good<41>(n) && good<43>(n) && good<47>(n) && good<53>(n) &&
        good<59>(n) && good<61>(n) && good<67>(n) && good<71>(n) &&
        good<73>(n) && good<79>(n) && good<83>(n) && good<89>(n) && good<97>(n);
}
struct Test {
    Z primorial=1;
    std::vector<std::vector<Z>> T;
    std::vector<U> submitted;
    unsigned B;
    bool reverse;
    W tested=0, survivors=0, hits=0;
    explicit Test(U X,bool r=false):reverse(r) {
        unsigned lo=2,hi=4000000;
        assert(fifth(hi)>=X);
        while (lo<hi) {
            unsigned m=(lo+hi)/2;
            if (fifth(m)>=X) hi=m; else lo=m+1;
        }
        B=lo;
        std::vector<bool> sieve(B+1,true);
        for (W p=2;p<=B;++p) if(sieve[p]) {
            for (W q=p*p;q<=B;q+=p) sieve[q]=false;
            if(p>97) primorial*=p;
        }
        submitted.reserve(batch);
    }
    void finalize(const Z& rem,unsigned i) {
        U n=submitted[i];
        Z N=T.front()[i],g,gg;
        mpz_gcd(g.get_mpz_t(),rem.get_mpz_t(),N.get_mpz_t());
        gg=g*g;
        if (!mpz_divisible_p(N.get_mpz_t(),gg.get_mpz_t())) return;
        // Remove all factors recorded in g plus wheel primes (known valuations >=2).
        N /= gg;
        for (;;) {
            mpz_gcd(gg.get_mpz_t(),N.get_mpz_t(),g.get_mpz_t());
            if(gg==1) break;
            N/=gg;
        }
        static constexpr unsigned small[]={2,3,5,7,11,13,17,19,23,29,31,37,
            41,43,47,53,59,61,67,71,73,79,83,89,97};
        U v=as_u(N);
        for(unsigned p:small) while(v%p==0) v/=p;
        Z R=as_z(v),r;
        if(mpz_perfect_square_p(R.get_mpz_t()) || mpz_root(r.get_mpz_t(),R.get_mpz_t(),3)) {
            ++hits;
            static std::mutex mutex;
            std::lock_guard<std::mutex> lock(mutex);
            if (reverse) std::cout<<"HIT(reversed) "<<str(n-1)<<' '<<str(n)<<'\n';
            else std::cout<<"HIT "<<str(n)<<' '<<str(n+1)<<'\n';
        }
    }
    void descend(const Z& rem, unsigned level,unsigned i) {
        if(!level) { finalize(rem,i); return; }
        Z r;
        mpz_mod(r.get_mpz_t(),rem.get_mpz_t(),T[level-1][2*i].get_mpz_t());
        descend(r,level-1,2*i);
        if(2*i+1<T[level-1].size()) {
            mpz_mod(r.get_mpz_t(),rem.get_mpz_t(),T[level-1][2*i+1].get_mpz_t());
            descend(r,level-1,2*i+1);
        }
    }
    void flush() {
        if(submitted.empty())return;
        T.clear(); T.emplace_back();
        for(U n:submitted) T.front().push_back(as_z(n));
        for(unsigned i=0;T[i].size()>1;++i) {
            T.emplace_back();
            for(unsigned j=0;j<T[i].size();j+=2)
                if(j+1<T[i].size()) T.back().emplace_back(T[i][j]*T[i][j+1]);
                else T.back().push_back(T[i][j]);
        }
        Z r=primorial%T.back().front();
        descend(r,T.size()-1,0);
        submitted.clear();
    }
    void add(U n) {
        ++tested;
        if (!wheel(n)) return;
        ++survivors; submitted.push_back(n);
        if(submitted.size()==batch)flush();
    }
};
W cube_root(U x) {
    W lo=0,hi=1000000001;
    assert(U(hi)*hi*hi>x);
    while(hi-lo>1) {
        W m=(lo+hi)/2;
        if(U(m)*m*m<=x)lo=m; else hi=m;
    }
    return lo;
}
struct Job { U a; W begin,end; };
int main(int argc,char**argv) {
    if(argc!=2 && argc!=3)return 2;
    bool rev=(argc==3 && std::string(argv[2])=="reverse");
    if(argc==3 && !rev)return 2;
    std::string sv(argv[1]);
    if(sv.size()>28 || sv.empty()) return 2;
    U X=0;
    for(char c:sv){if(c<'0'||c>'9')return 2; X=10*X+(c-'0');}
    constexpr U max_input=U(1000000000)*1000000000*1000000000;
    if(X>max_input) return 2;
    unsigned cap=0;
    while(fourth(cap+1)<=X)++cap;
    std::vector<bool> sf(cap+1,true);
    for(W p=2;p*p<=cap;++p) for(W b=p*p;b<=cap;b+=p*p)sf[b]=false;
    std::vector<Job> jobs;
    W kernels=0, expected=0;
    constexpr W chunk=262144;
    for(W c=1;fifth(c)<=X;++c)if(sf[c]) {
        U c5=fifth(c);
        for(W b=1;fourth(b)<=X/c5;++b)if(sf[b] && std::gcd(b,c)==1) {
            U A=fourth(b)*c5; ++kernels;
            W lim=cube_root(X/A);
            expected+=lim;
            for(W x=1;x<=lim;x+=chunk)
                jobs.push_back({A,x,std::min(lim+1,x+chunk)});
        }
    }
    std::cout<<"starting "<<jobs.size()<<" jobs, "<<expected<<" canonical values, threads="
        <<omp_get_max_threads()<<std::endl;
    W tested=0,survivors=0,hits=0; unsigned B=0;
    #pragma omp parallel reduction(+:tested,survivors,hits) reduction(max:B)
    {
        Test t(X+1,rev);
        #pragma omp for schedule(dynamic,4)
        for(W q=0;q<jobs.size();++q) {
            auto j=jobs[q];
            for(W x=j.begin;x<j.end;++x) {
                U m=j.a*x*x*x;
                if(rev)t.add(m+1);
                else if(m>1)t.add(m-1);
            }
        }
        t.flush();
        tested+=t.tested; survivors+=t.survivors; hits+=t.hits; B=t.B;
    }
    assert(tested==expected-(!rev && X>=1));
    std::cout<<"ceiling_on_3full="<<str(X)<<" B="<<B<<" kernels="<<kernels
        <<" tested="<<tested<<" wheel="<<survivors<<" hits="<<hits<<'\n';
}
