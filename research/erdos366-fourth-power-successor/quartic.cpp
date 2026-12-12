#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using W = std::uint64_t;
using U = __uint128_t;
using Z = mpz_class;
static_assert(sizeof(unsigned long)==8);
U pow5(W x) {return U(x)*x*x*x*x;}
W oddcore(W x) {assert(x>0);while(!(x&1)) x/=2;return x;}
Z as_z(U x) { unsigned long a[2]={static_cast<unsigned long>(x),static_cast<unsigned long>(x>>64)};Z n;mpz_import(n.get_mpz_t(),2,-1,sizeof(a[0]),0,0,a);return n;}
struct ExactQuad {
    std::vector<unsigned> primes;
    unsigned cutoff;
    explicit ExactQuad(U cap) {
        W l=2,r=4000000; assert(pow5(r)>=cap);
        while(l<r) {W m=(l+r)/2;if(pow5(m)>=cap)r=m;else l=m+1;}
        cutoff=l;
        std::vector<bool> p(cutoff+1,true);
        for(W k=2;k<=cutoff;++k) if(p[k]) {
            for(W j=k*k;j<=cutoff;j+=k) p[j]=false;
            if(k%4==1) primes.push_back(k);
        }
    }
    bool check(U a) const {
        for(unsigned p: primes) {
            if(a%p!=0) continue;
            a/=p;if(a%p!=0) return false;do{a/=p;}while(a%p==0);
            if(a==1)return true;
        }
        Z n=as_z(a),r;
        return mpz_perfect_square_p(n.get_mpz_t())||mpz_root(r.get_mpz_t(),n.get_mpz_t(),3);
    }
};
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    std::string s=argv[1];if(s.empty()||s.size()>15||s.find_first_not_of("0123456789")!=s.npos)return 2;
    W n=std::stoull(s);if(n<2||n>100000000000000ULL)return 2;
    const W cap=n+1;
    W k=1;while(U(k+1)*(k+1)*(k+1)<=cap)++k;
    std::vector<bool> sf(k+1,true);
    for(W p=3;p*p<=k;p+=2) if(sf[p])
        for(W j=p*p;j<=k;j+=2*p*p)sf[j]=false;
    std::vector<W> v;
    for(W b=1;b<=k;b+=2) if(sf[b]) {
        W b3=b*b*b;
        for(W a=1;U(a)*a*b3<=cap;a+=2) v.push_back(a*a*b3);
    }
    std::sort(v.begin(),v.end());
    assert(std::adjacent_find(v.begin(),v.end())==v.end());
    auto present=[&](W x){return std::binary_search(v.begin(),v.end(),x);};
    W even=0,odd=0,hits=0;
    ExactQuad q(U(n)*n+1);
    auto test=[&](W x){
        assert(x>=2&&x<=n);
        if(n<=100000)std::cout<<"linear="<<x<<'\n';
        if(x%2==0)++even;else ++odd;
        U r=U(x)*x+1; if(x&1)r/=2;
        if(q.check(r)){++hits;std::cout<<"hit="<<x<<'\n';}
    };
    for(W u:v) {
        if(u+1<=n&&present(u+2))test(u+1);
        if(2*u+1<=n&&present(oddcore(u+1)))test(2*u+1);
        if(u>1&&2*u-1<=n&&present(oddcore(u-1)))test(2*u-1);
    }
    std::cout<<"xmax="<<n<<" odd_powerful="<<v.size()<<" even_candidates="<<even
             <<" odd_candidates="<<odd<<" prime_cutoff="<<q.cutoff<<" hits="<<hits<<'\n';
}
