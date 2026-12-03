// Independent cubefull enumeration by sorted prime powers, with direct trial
// division of the quadratic factor. Input is the exponent t in X=10^(3t).
#include <algorithm>
#include <cstdint>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using W=__uint128_t;
using U=uint64_t;

static bool power_le(U u, unsigned k, W v) {
    W n=1;
    for(unsigned i=0;i<k;i++) {
        if(u && n>v/u)return false;
        n*=u;
    }
    return n<=v;
}
static U root(W v,unsigned k) {
    U lo=0,hi=1;
    while(power_le(hi,k,v))hi*=2;
    while(hi-lo>1){
        const auto m=lo+(hi-lo)/2;
        if(power_le(m,k,v))lo=m;
        else hi=m;
    }
    return lo;
}
static std::string decimal(W n) {
    if(!n)return "0";
    std::string s;
    for(;n;n/=10)s.push_back(char('0'+n%10));
    std::reverse(s.begin(),s.end());return s;
}
int main(int argc,char **argv) {
    if(argc!=2) throw std::runtime_error("pass t between 1 and 18, for X=10^(3t)");
    const auto t=std::stoi(argv[1]);
    if(t<1||t>18)throw std::runtime_error("t out of reference range");
    U A=1;
    for(int i=0;i<t;i++)A*=10;
    const U M=A+1, large=root(W(A)*A+A+1,7)+1;
    const U bound=std::max(root(M,3),large);
    std::vector<bool> composite(bound+1);
    std::vector<U> primes, factor_primes;
    for(U p=2;p<=bound;p++) if(!composite[p]) {
        if(p!=3)primes.push_back(p);
        if(p<=large&&p%3==1)factor_primes.push_back(p);
        for(U j=p*p;j<=bound;j+=p)composite[j]=true;
    }
    auto cubefull=[&](W w){
        for(U p:factor_primes) {
            if(w==1)return true;
            if(w%p)continue;
            int val=0;
            do{w/=p;val++;}while(w%p==0);
            if(val<3)return false;
        }
        for(unsigned e:{3,4,5}){
            const U z=root(w,e);
            W x=1;for(unsigned j=0;j<e;j++)x*=z;
            if(x==w)return true;
        }
        return false;
    };
    U checks[2]={},hits[2]={};
    auto process=[&](U n,bool has3){
        for(unsigned d=0;d<2;d++){
            const U c=d?n-1:n+1;
            if(c<2||c>A||(d&&c==A))continue;
            const W f=d?W(c)*c-c+1:W(c)*c+c+1;
            if(has3!=(f%3==0) || (has3 && f%9==0))throw std::runtime_error("3-adic identity");
            checks[d]++;
            if(cubefull(has3?f/3:f)){
                hits[d]++;
                if(t<=12){const W cc=W(c)*c*c;std::cout<<decimal(d?cc:cc-1)<<" "<<decimal(d?cc+1:cc)<<"\n";}
                else std::cout<<"hit at cube base "<<c<<", direction "<<d<<"\n";
            }
        }
    };
    std::function<void(U,size_t)> gen=[&](U n,size_t start){
        process(n,false);
        for(U u=n;u<=M/9;){
            u*=9;process(u,true);
            for(;u<=M/3;){u*=3;process(u,true);}
            break;
        }
        for(size_t i=start;i<primes.size();i++){
            const U p=primes[i];
            if(W(p)*p*p>M/n)break;
            for(U z=n*p*p*p;;z*=p){
                gen(z,i+1);
                if(z>M/p)break;
            }
        }
    };
    gen(1,0);
    std::cout<<"X=10^"<<3*t<<" before "<<checks[0]<<" hits "<<hits[0]
             <<" after "<<checks[1]<<" hits "<<hits[1]<<"\n";
}
