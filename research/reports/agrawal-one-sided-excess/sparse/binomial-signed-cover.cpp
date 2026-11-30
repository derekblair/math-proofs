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
void setup(){
  B e=E,e2=e*e,e3=e2*e,e4=e3*e;
  B lo=6*e3-6*e2+3*e-1, hi=24*e4-24*e3+12*e2-4*e+1;
  U a=floordiv(lo*F,6*e3).get_ui(),b=ceildiv(hi*F,24*e4).get_ui();
  elo[0]=ehi[0]=F;
  for(U i=1;i<=L;i++){elo[i]=mullo(elo[i-1],a);ehi[i]=mulhi(ehi[i-1],b);}
}

#include <unordered_map>

constexpr U M=65536, QCAP=32768, V=16384;
const U FORTY=U(1)<<40;
std::vector<U> topcap;
std::unordered_map<U,std::vector<U>> modecache;
U cap_one(U L,U k){
  if(k==0 || k==L)return F;
  B num=4*B(F)*F*L, den=25*B(k)*(L-k), z=floordiv(num,den),root;
  mpz_sqrt(root.get_mpz_t(),z.get_mpz_t());
  U r=root.get_ui();
  if(B(r)*r*den<num)r++;
  return std::min(F,r);
}
U cap_top(U j){
  if(!j)return F;
  U m=sqrt_floor((W(9)*F*F)/(25*j));
  if(W(m)*m*25*j<W(9)*F*F)m++;
  return m;
}
U mass_at(U L,U k,U K){
  auto it=modecache.find(L);
  if(it==modecache.end()){
    if(modecache.size()>4)modecache.clear();
    std::vector<U> c(std::min(L,K+1));
    for(U k=0;k<c.size();k++)c[k]=cap_one(L,k);
    it=modecache.emplace(L,std::move(c)).first;
  }
  return it->second[k];
}
Bound devn(U n,U k,U q){
  assert(k<=n && 0<q && q<n*P);
  Bound a=dev(k,q),b=dev(n-k,n*P-q);
  W hi=W(a.hi)+b.hi,lo=W(a.lo)+b.lo;
  return {U(std::min<W>(lo,W(1)<<63)),U(std::min<W>(hi,W(1)<<63))};
}
U q_cap(U L,U R){
  U v=std::min(R*P/2,QCAP*P);
  if(L>=4*V){
    U sl=sqrt_floor(W(L)*(L-4*V)*P*P);
    v=std::min(v,(L*P-sl+1)/2);
  }
  return v;
}
struct Out {U boxes=0,checks=0,depth=0; bool ok=true;};
U quantize(U z,U g){return g*(z/g);}
Out slab(U L,U R,U maxdepth,U blockden,U nwidth){
  modecache.clear();
  U K=std::min(R,M), qmax=q_cap(L,R);
  U tail=(R>M);
  Out out;
  auto guard=[&](U x,U y)->bool{
    out.checks++;
    U S=std::max(L,(2*x+P-1)/P);
    std::array<W,A> du{},dl{};
    U mu=(x+y)/(2*P),sig=sqrt_floor(y/P);
    U limiting=std::min(K+1,S);
    for(U k=0;k<limiting;){
      U dist=k>mu?k-mu:mu-k;
      U end=std::min(limiting-1,k+(k && dist>2*sig?(dist-2*sig)/blockden:0));
      U m=std::max(mass_at(S,k,K),mass_at(S,end,K));
      bool lower=k*P<y,upper=end*P>x;
      U dlo=0,dhi=0,ulo=0,uhi=0;
      if(lower){dlo=(end*P<x)?devn(R,end,x).lo:0; dhi=devn(S,k,y).hi;}
      if(upper){ulo=(y<k*P)?devn(R,k,y).lo:0; uhi=devn(S,end,x).hi;}
      for(int j=0;j<A;j++){
        auto [r,d,cap]=rates[j];
        if(lower){U v=mulhi(eh(dlo,r,d),F-el(dhi,d-r,d));dl[j]+=W(end-k+1)*mulhi(m,v);}
        if(upper){U v=mulhi(eh(ulo,r,d),F-el(uhi,d-r,d));du[j]+=W(end-k+1)*mulhi(m,v);}
        if(dl[j]>=cap||du[j]+tail>=cap)return false;
      }
      k=end+1;
    }
    if(S<=K){
      U J=R-S;
      if(topcap.size()<=J){U o=topcap.size();topcap.resize(J+1);for(U j=o;j<=J;j++)topcap[j]=cap_top(j);}
      for(U j=0;j<=J;){
        U end=std::min(J,j+(j?nwidth+j/blockden:0));
        U d0=devn(S+end,S,y).lo;
        for(int i=0;i<A;i++){
          auto [a,d,cap]=rates[i];
          du[i]+=W(end-j+1)*mulhi(topcap[j],eh(d0,a,d));
          if(du[i]+tail>=cap)return false;
        }
        j=end+1;
      }
    }
    return true;
  };
  std::function<bool(U,U,U)> go=[&](U lo,U hi,U depth)->bool{
    if(guard(lo,hi)){out.boxes++;out.depth=std::max(out.depth,depth);return true;}
    if(hi-lo<=1 || depth>=maxdepth)return false;
    U m=(lo+hi)/2;
    return go(lo,m,depth+1) && go(m,hi,depth+1);
  };
  out.ok=go(P/64,qmax,0);
  return out;
}

int main(int argc,char**argv){
  if(argc!=4)return 2;
  U start=std::strtoull(argv[1],nullptr,10),last=std::strtoull(argv[2],nullptr,10),width=std::strtoull(argv[3],nullptr,10);
  assert(start>=2 && start<=last && last<=655359 && width>=2);
  for(auto& a:rates)std::cin>>a.r>>a.d>>a.cap;
  setup();
  U nslabs=0,boxes=0,attempts=0,checks=0; topcap={F};
  std::function<void(U,U)> check=[&](U L,U R){
    attempts++;
    auto o=slab(L,R,20,48,0);
    checks+=o.checks;
    if(!o.ok){
      if(L==R){std::cerr<<"FAIL "<<L<<"\n";std::exit(1);}
      U mid=(L+R)/2;check(L,mid);check(mid+1,R);return;
    }
    nslabs++; boxes+=o.boxes;
    std::cout<<"SLAB "<<L<<" "<<R<<" BOXES "<<o.boxes<<" DEPTH "<<o.depth<<std::endl;
  };
  for(U L=start;L<=last;){
    U R=std::min(last,L+L/width);
    check(L,R);L=R+1;
  }
  std::cout<<"DONE "<<start<<" "<<last<<" slabs="<<nslabs<<" boxes="<<boxes<<" attempts="<<attempts
    <<" tests="<<checks<<" guards="<<boxes*2*A<<std::endl;
}
