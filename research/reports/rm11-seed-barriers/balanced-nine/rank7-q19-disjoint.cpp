#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
static int chi(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W)return;
  std::vector<int>X;for(U s=W;s;s&=s-1)X.push_back(std::countr_zero(s));
  U p=0,n=0,ng=0;
  for(int x=0;x<32;x++){
   int w=((pc(W)-2*pc(W&C[x]))%3+3)%3;
   if(w==1)p|=bit(x);
   if(w==2)n|=bit(x);
  }
  for(unsigned i=0;i<(1u<<(X.size()-1));i++){
   if(i){
    int x=X[1+std::countr_zero(i)];U t=bit(x),m=ng&t?~C[x]:C[x],s=~m,z=~(p|n);
    U pp=(z&s)|(n&m),nn=(z&m)|(p&s);p=pp;n=nn;ng^=t;
   }
   U F=p|n;if(!F)continue;
   use(F,n&bit(std::countr_zero(F))?n^F:n);
  }
 };
 for(U base=Q;;base=(base-1)&Q){
  int e=defect-2*(pc(Q)-pc(base));
  if(e>=0){
   auto go=[&](auto&&self,U rem,int n,U s)->void{
    if(!n){scan(s);return;}
    while(pc(rem)>=n){U x=rem&-rem;rem^=x;self(self,rem,n-1,s|x);}
   };
   go(go,~Q,e,base);
  }
  if(!base)break;
 }
}


int main(int argc,char**argv){
 assert(argc==2);int mode=std::atoi(argv[1]);assert(mode==104||mode==107);
 U J=1,K=bit(0)|bit(31);for(int i=0;i<5;i++)J|=bit(1<<i);
 U H=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)H|=bit((i==5?0:1<<i)^(j==5?0:1<<j));
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 using Dict=std::map<U,std::set<U>>;Dict principal,peripheral;
 if(mode==104)spectra(J,3,C,[&](U f,U n){if(pc(f)==18)peripheral[f].insert(n);});
 else{
  spectra(H,0,C,[&](U f,U n){if(pc(f)==18)principal[f].insert(n);});
  spectra(K,4,C,[&](U f,U n){if(pc(f)==18)peripheral[f].insert(n);});
 }
 const auto &first=mode==104?peripheral:principal;
 uint64_t shapes=0,pairs=0,joins=0,hits=0,phys=0;
 auto check=[&](U F,U G,U a,U b,U c,U d){
  hits++;
  U X=F&G;U S[4]={F,F,G,G},N[4]={a,b,c,d};std::array<int,4>tord{0,1,2,3};
  while(true){
   if(mode==107&&tord[0]!=0)break;
   U s[4],n[4];
   for(int i=0;i<4;i++){s[i]=S[tord[i]];n[i]=N[tord[i]]^(mode==104&&i==3?s[i]&C[31]:0);}
   U all=(n[0]^n[1]^n[2]^n[3])&X;assert(all==0||all==X);
   if(all==X)n[0]^=s[0];
   std::vector<int> pts;
   for(int x=0;x<32;x++)for(int t=0;t<4;t++){
    int v=0;for(int i=0;i<4;i++)if((s[i]>>x)&1)v+=chi(t,i)*(1-2*int((n[i]>>x)&1));
    if(v%3)pts.push_back((x<<1)|(t&1)|((t&2)<<5));
   }
   assert(pts.size()==21);
   bool ok=true;
   for(int y=1;y<128;y++){
    int aa=0,bb=0;for(int z:{0,1,2,4,8,16,32,62,64,65})aa+=chi(y,z);
    for(int z:pts)bb+=chi(y,z);
    if(std::abs(aa)+std::abs(bb)>11){ok=false;break;}
   }
   if(ok){phys++;printf("LIVE %d",mode);for(int z:pts)printf(" %d",z);puts("");}
   if(!std::next_permutation(tord.begin(),tord.end()))break;
  }
 };
 for(const auto&[F,a]:first){
  auto m=peripheral.find(F);if(m==peripheral.end())continue;shapes++;
  auto &b=m->second;
  for(U f=F;f;f&=f-1)for(U g=~F;g;g&=g-1){
   U G=F^bit(std::countr_zero(f))^bit(std::countr_zero(g));
   if(mode==104&&G<=F)continue;
   auto it=peripheral.find(G);if(it==peripheral.end())continue;
   auto &q=it->second;U X=F&G,z=bit(std::countr_zero(X)),omega=mode==104?X&C[31]:0;
   pairs++;
   auto canon=[&](U n){return n&z?n^X:n;};
   std::map<U,std::vector<std::pair<U,U>>> pairsG;
   for(U c:q)for(U d:q)if(c<=d)pairsG[canon((c^d)&X)].emplace_back(c,d);
   for(U u:a)for(U v:b){
    if(mode==104&&u>v)continue;
    joins++;
    auto m=pairsG.find(canon(((u^v)&X)^omega));
    if(m!=pairsG.end())for(auto [c,d]:m->second)check(F,G,u,v,c,d);
   }
  }
 }
 printf("mode %d first %zu periph %zu eligible first %llu pairs %llu joins %llu signed %llu full %llu\n",mode,first.size(),peripheral.size(),
 (unsigned long long)shapes,(unsigned long long)pairs,(unsigned long long)joins,(unsigned long long)hits,(unsigned long long)phys);
}
