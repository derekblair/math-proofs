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
    std::vector<W> labels;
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
            std::cout<<"CUBE_HIT multiplier="<<labels[i]<<" residual="<<str(n)<<'\n';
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
        submitted.clear(); labels.clear();
    }
    void add(U n,W label) {
        ++tested;
        if (!wheel(n)) return;
        ++survivors; submitted.push_back(n); labels.push_back(label);
        if(submitted.size()==batch)flush();
    }
};

int main(int argc, char**argv) {
    if(argc!=2)return 2;
    std::string sv(argv[1]);
    if(sv.empty()||sv.size()>15)return 2;
    W X=0;
    for(char c:sv){if(c<'0'||c>'9')return 2; X=10*X+(c-'0');}
    if(X<2||X>100000000000000ULL)return 2;
    W bcap=0;
    while(U(bcap+1)*(bcap+1)*(bcap+1)<X)++bcap;
    std::vector<bool> sf(bcap+1,true);
    for(W p=2;p*p<=bcap;++p) for(W b=p*p;b<=bcap;b+=p*p)sf[b]=false;
    struct Bucket {W a;bool multiple_three;};
    std::vector<Bucket> jobs;
    for(W p3=1;p3<X;p3*=3)
        for(W b=1;b<=bcap && U(p3)*b*b*b<X;++b)
            if(sf[b] && b%3!=0) jobs.push_back({p3*b*b*b,p3>1});
    const U limit=U(X)*X+X+1;
    std::cout<<"start cube ceiling "<<X<<" jobs="<<jobs.size()<<std::endl;
    W tested=0,survivors=0,hits=0; unsigned B=0;
    #pragma omp parallel reduction(+:tested,survivors,hits) reduction(max:B)
    {
        Test t(limit);
        #pragma omp for schedule(dynamic,1)
        for(W j=0;j<jobs.size();++j) {
            auto v=jobs[j];
            for(W y=1;U(v.a)*y*y<X;++y) if(y%3!=0) {
                W x=1+v.a*y*y;
                U residual=U(x)*x+x+1;
                if(v.multiple_three) {
                    assert(x%3==1 && residual%3==0 && residual%9!=0);
                    residual/=3;
                } else {
                    assert(x%3!=1 && residual%3!=0);
                }
                t.add(residual,x);
            }
        }
        t.flush(); tested+=t.tested; survivors+=t.survivors; hits+=t.hits; B=t.B;
    }
    std::cout<<"cube_ceiling="<<X<<" screened="<<tested<<" wheel="<<survivors
        <<" B="<<B<<" hits="<<hits<<'\n';
}
