// Directed integer pilot for both signed Poisson excesses.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <limits>
#include <vector>
#include <gmpxx.h>

using U=uint64_t; using W=__uint128_t; using B=mpz_class;
constexpr U P=1024, D=U(1)<<32, F=U(1)<<56, E=1024, L=32*E;
constexpr int A=17;
U lowdiv(W a,U d){return U(a/d);}
U updiv(W a,U d){return U((a+d-1)/d);}
U mullo(U x,U y){return lowdiv(W(x)*y,F);}
U mulhi(U x,U y){return updiv(W(x)*y,F);}
B floordiv(B a,const B& d){B q;mpz_fdiv_q(q.get_mpz_t(),a.get_mpz_t(),d.get_mpz_t());return q;}
B ceildiv(B a,const B& d){return -floordiv(-a,d);}
U sqrt_floor(W x){U a=0,b=U(1)<<60;while(b-a>1){U m=(a+b)/2;if(W(m)*m<=x)a=m;else b=m;}return a;}

struct Bound {U lo,hi;};
Bound dev(U k,U z){
  if(!k) return {z*(D/P),z*(D/P)};
  U x=k*P; if(x==z) return {0,0};
  B s=x+z,d=x>z?x-z:z-x,s2=s*s,s4=s2*s2,s5=s4*s,d2=d*d,d3=d2*d,d5=d3*d2;
  B den=15*s5, num=15*d*s4+5*d3*s2+3*d5;
  B pnum=2*B(k)*num*P;
  if(x<z)pnum=-pnum;
  pnum+=(B(z)-B(x))*den;
  B dden=den*P;
  B lo=floordiv(pnum*D,dden),hi=ceildiv(pnum*D,dden);
  B rem=ceildiv(2*B(k)*d5*d2*D,7*s5*(s2-d2));
  if(x<z)lo-=rem;else hi+=rem;
  if(lo<0)lo=0;
  B limit=U(1)<<63;
  assert(lo<=hi);
  return {lo>limit?U(1)<<63:lo.get_ui(),hi>limit?U(1)<<63:hi.get_ui()};
}
struct Tilt {U r,d,cap;};
std::array<Tilt,A> rates;
std::vector<U> elo(L+1),ehi(L+1),mass;
U eh(U d,U r,U s){W x=W(d)*r*E;W q=x/(W(D)*s);return ehi[U(std::min<W>(L,q))];}
U el(U d,U r,U s){W den=W(D)*s,q=(W(d)*r*E+den-1)/den;return q>L?0:elo[U(q)];}
U binaryFixed(U k,U step,bool upper,unsigned fuel=16){
  if(!fuel) return F;
  const U h=binaryFixed(k/2,step,upper,fuel-1);
  const auto mul=upper?mulhi:mullo;
  const U v=mul(h,h);
  return k%2 ? mul(v,step) : v;
}
void setup(U cut){
  B e=E,e2=e*e,e3=e2*e,e4=e3*e;
  B lo=6*e3-6*e2+3*e-1, hi=24*e4-24*e3+12*e2-4*e+1;
  U a=floordiv(lo*F,6*e3).get_ui(),b=ceildiv(hi*F,24*e4).get_ui();
  elo[0]=ehi[0]=F;
  for(U i=1;i<=L;i++){const U q=i-i%256,r=i%256;elo[i]=mullo(binaryFixed(q,a,false),binaryFixed(r,a,false));ehi[i]=mulhi(binaryFixed(q,b,true),binaryFixed(r,b,true));}
  mass.assign(cut+1,F);
  B fact=1;
  for(U k=1;k<=cut;k++){
    U m=sqrt_floor((W(4)*F*F)/(25*k));
    if(W(m)*m*25*k<W(4)*F*F)m++;
    mass[k]=m;
    if(k<=32){
      fact*=k;
      B pk;mpz_ui_pow_ui(pk.get_mpz_t(),k,k);
      U exact=ceildiv(pk*ehi[k*E],fact).get_ui();
      mass[k]=std::min(mass[k],exact);
    }
    // The true Poisson self-mode is nonincreasing.
    if(k<=32) mass[k]=std::min(mass[k],mass[k-1]);
  }
}

int main(int argc,char**argv){
  if(argc!=3)return 2;
  U Q=std::strtoull(argv[1],nullptr,10), K=std::strtoull(argv[2],nullptr,10);
  assert(1<=Q&&Q<=32768&&Q<K&&K<=65536);
  for(auto& a:rates)std::cin>>a.r>>a.d>>a.cap;
  setup(K);
  U boxes=0,tests=0,maxdepth=0,acceptedRows=0; W minslack=~W(0);
  auto test=[&](U x,U y,U radiusFactor,U divisor)->bool{
    ++tests;
    std::array<W,A> lo{},hi{};
    U sigma=sqrt_floor(y/P),rows=0;
    for(U k=0;k<=K;){
      U m=(x+y)/(2*P),dist=k>m?k-m:m-k;
      U n=std::min(K,k+(dist>radiusFactor*sigma? (dist-radiusFactor*sigma)/divisor:0));
      ++rows;
      bool lower=k*P<y, upper=n*P>x;
      U d0=0,d1=0,D0=0,D1=0;
      if(lower){d0=(n*P<x)?dev(n,x).lo:0;d1=dev(k,y).hi;}
      if(upper){D0=(y<k*P)?dev(k,y).lo:0;D1=dev(n,x).hi;}
      for(int j=0;j<A;j++){
        auto [r,d,cap]=rates[j];
        if(lower){U t=mulhi(eh(d0,r,d),F-el(d1,d-r,d));lo[j]+=W(n-k+1)*mulhi(mass[k],t);}
        if(upper){U t=mulhi(eh(D0,r,d),F-el(D1,d-r,d));hi[j]+=W(n-k+1)*mulhi(mass[k],t);}
        if(lo[j]>=cap||hi[j]>=cap){if(y-x==1)std::cerr<<"guard "<<j<<" "<<U(lo[j])<<" "<<U(hi[j])<<" "<<cap<<" k="<<k<<"\n";return false;}
      }
      k=n+1;
    }
    acceptedRows+=rows;
    for(int j=0;j<A;j++)minslack=std::min(minslack,W(rates[j].cap)-std::max(lo[j],hi[j]));
    return true;
  };
  std::function<void(U,U,U)> go=[&](U x,U y,U depth){
    constexpr std::array<std::array<U,2>,8> choices={{{1,8},{1,12},{1,16},{1,20},{1,24},{1,32},{2,32},{2,48}}};
    for(auto [radius,divisor]:choices){
      if(test(x,y,radius,divisor)){
        boxes++; maxdepth=std::max(maxdepth,depth);
        std::cout<<x<<'\t'<<y<<'\t'<<radius<<'\t'<<divisor<<'\n';
        return;
      }
    }
    if(y-x<=1){std::cerr<<"FAIL "<<x<<" "<<y<<"\n";std::exit(1);}
    U m=(x+y)/2;go(x,m,depth+1);go(m,y,depth+1);
  };
  go(P/64,Q*P,0);
  std::cout<<"Q="<<Q<<" K="<<K<<" boxes="<<boxes<<" tested="<<tests<<" depth="<<maxdepth
           <<" minslack="<<U(minslack)<<" guards="<<boxes*2*A<<" acceptedRows="<<acceptedRows<<"\n";
}

