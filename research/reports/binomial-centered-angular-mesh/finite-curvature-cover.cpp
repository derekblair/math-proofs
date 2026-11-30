#include <iostream>
#include <unordered_map>
#include <functional>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <gmpxx.h>
#include <cmath>
using I=int64_t; using U=uint64_t; using W=__uint128_t;
constexpr I S=1024,V=1LL<<40; constexpr int MAX=5599;
// GMP gives exact polynomial quotients beyond 128-bit at high counts.
// All count bounds, row sums and comparisons below are integral.
using B=mpz_class;
B big(W w){return (B(U(w >> 64)) << 64)+B(U(w));}
B ceil_div(const B& a,const B& b){return (a+b-1)/b;}
U dev1(U k, U z){
  if(!k)return z<<30;
  U x=1024*k;
  B s=x+z,d=x>z?x-z:z-x;
  B s2=s*s,s4=s2*s2,s5=s4*s,d2=d*d,d3=d2*d,d5=d3*d2;
  if(x>=z){B num=15*d2*s4+5*(s+d)*d3*s2+3*(s+d)*d5;B res=(num<<30)/(15*s5); return res.get_ui();}
  B pos=105*d2*s4*(s+d),neg=35*(s-d)*d3*s2*(s+d)+21*(s-d)*d5*(s+d)+15*d5*d2;
  if(pos<=neg)return 0;
  B res=((pos-neg)<<30)/(105*s5*(s+d));
  return res.get_ui();
}
I root(I x) {
 I r=I(std::sqrt(double(x)));
 while((r+1)*(r+1)<=x)++r;
 while(r*r>x)--r;
 return r;
}
int width(int L,int d1,int d2){
 if(L==12)return 0;
 return L/(L<=1620? d1 : d2);
}
int main(int argc,char** argv){
  if(argc!=3)return 2;
  const int d1=atoi(argv[1]), d2=atoi(argv[2]);
  const int divisor=8, mult=3;

  std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
  int nR; std::cin>>nR;
  std::vector<std::pair<U,W>> rates;
  for(int i=0;i<nR;i++){U a;std::string z;std::cin>>a>>z;W lim=0;for(auto c:z)lim=10*lim+(c-'0');rates.push_back({a,lim});}
  std::vector<U> ex(32769);for(auto &e:ex)std::cin>>e;

  int closed=0,deep=0,failed=0,slabs=0; I worst=1000000;
  for(int L=1;L<=MAX;){
    const int N=std::min(MAX,L+width(L,d1,d2)), end=std::min(N,1599);
    const I cap=std::min({N*S/2,800*S,L<1600?800*S : L*512-root(I(262144)*L*(L-1600))});
    std::vector<U> mass(end+1);for(auto &e:mass)std::cin>>e;
    auto test=[&](I lo,I hi)->I{
      W sums[4]={65536,65536,65536,65536};
      I r=I(std::sqrt(double(hi)));
      while((r+1)*(r+1)<=hi)++r;
      while(r*r>hi)--r;
      r=r/32+1;
      for(int k=0;k<=end;){
        int v=std::min(end+1,k+1+int(std::max(I(0),std::abs(k-lo/1024)-mult*r)/divisor));
        auto dv=[&](U k,U z){return dev1(k,z)+dev1(N-k,N*1024-z);};
        U d=1024*(v-1)<lo?dv(v-1,lo):hi<1024*k?dv(k,hi):0;
        W w=W(v-k)*std::max(mass[k],mass[v-1]);
        for(int i=0;i<nR;i++){
          U ix=std::min(U(32768),U((W(rates[i].first)*d)>>46))/8*8;
          sums[i]+=w*ex[ix];
          if(sums[i]>=rates[i].second)return -1;
        }
        k=v;
      }
      I gap=1000000;
      for(int i=0;i<nR;i++)gap=std::min(gap,I(((rates[i].second-sums[i])*1000000)>>80));
      return gap;
    };
    auto curvature=[&](I lo,I hi)->I{
      if(lo==0)return -1;
      W mass0[4]={0}, mass1[4]={0}, left[4]={0}, right[4]={0};
      const I r=root(hi)/32+1, delta=hi-lo;
      const I w2=delta*delta;
      for(int k=0;k<=end;){
        const int v=std::min(end+1,k+1+int(std::max(I(0),std::abs(k-lo/1024)-mult*r)/divisor));
        auto dv=[&](U k,U z){return dev1(k,z)+dev1(N-k,N*1024-z);};
        auto at=[&](U z)->U{return 1024*U(v-1)<z?dv(v-1,z):z<1024*U(k)?dv(k,z):0;};
        U d=1024*(v-1)<lo?at(lo):hi<1024*k?at(hi):0;
        U dl=at(lo), du=at(hi);
        W w=W(v-k)*std::max(mass[k],mass[v-1]);
        for(int j=0;j<nR;j++){
          auto integ=[&](U x){return w*ex[std::min(U(32768),U((W(rates[j].first)*x)>>46))/8*8];};
          W g=integ(d);
          mass0[j]+=g; mass1[j]+=W(v-1)*g;
          left[j]+=integ(dl); right[j]+=integ(du);
        }
        k=v;
      }
      I gap=1000000;
      for(int j=0;j<nR;j++){
        B alpha=B(rates[j].first)*B(U(w2));
        B err=ceil_div(alpha*big(mass1[j]),B(U(lo))*B(U(lo))*524288UL);
        err+=ceil_div(alpha*big(mass0[j])*4,B(U(N))*549755813888UL);
        B needed=big(std::max(left[j],right[j])+65536)+err;
        B allowance=big(rates[j].second);
        if(needed>=allowance)return -1;
        B g=((allowance-needed)*1000000)>>80;
        gap=std::min(gap,I(g.get_ui()));
      }
      return gap;
    };
    std::function<void(I,I,int)> go=[&](I lo,I hi,int d){
      auto gap=test(lo,hi);
      bool curved=gap<0;
      if(curved)gap=curvature(lo,hi);
      if(gap>=0){closed++; std::cout<<"LEAF "<<L<<" "<<N<<" "<<lo<<" "<<hi<<" "<<gap<<" "<<curved<<"\n";worst=std::min(worst,gap);deep=std::max(deep,d);return;}
      if(lo+1>=hi){failed++;std::cerr<<"failed "<<L<<" "<<N<<" "<<lo<<" "<<hi<<"\n";exit(1);}
      I m=(lo+hi)/2;go(lo,m,d+1);go(m,hi,d+1);
    };
    go(0,cap,0);std::cout<<"END"<<std::endl;slabs++;L=N+1;
  }
  std::cout<<"DONE "<<slabs<<" "<<closed<<" "<<deep<<" "<<failed<<" "<<worst<<std::endl;
}
