#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
#include <unordered_set>
#include <cstdlib>
#include <numeric>
#include <type_traits>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W){if constexpr(std::is_invocable_v<Fn,U,U,U>)use(0,0,0);else use(0,0);return;}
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
   U v=n&bit(std::countr_zero(F))?n^F:n;
   if constexpr(std::is_invocable_v<Fn,U,U,U>)use(F,v,ng);else use(F,v);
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

#include <unordered_map>
using D=std::unordered_map<U,std::vector<U>>;
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(){
 U H=0x9006c442U,Q=0x15544000U,Q2=0;
 for(U u=Q;u;u&=u-1)Q2|=bit(std::countr_zero(u)^2);
 assert(!(H&Q2));
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 int A[32]{};for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,4,8,15,16,17})A[y]+=chi(x,y);
 D low,high,other;
 spectra(Q,1,C,[&](U f,U n){if(pc(f)==19)low[f].push_back(n);});
 assert(low.size()==512);
 for(auto&[f,v]:low)assert(v.size()==1);
 spectra(Q,0,C,[&](U f,U n){if(pc(f)==20)high[f].push_back(n);});
 std::set<std::pair<U,U>> shapes;
 std::set<U>need;
 uint64_t total=0,tries=0,match=0;
 for(auto &[F,_]:high)for(U x=F;x;x&=x-1){
  U b=x&-x,G=F^b;if(!low.contains(G))continue;
  total++;
  bool ok=true;
  for(int y=1;y<32;y++){
   int B=20-2*pc(F&C[y])+(b&C[y]?-1:1);
   if(abs(B)+abs(A[y])>11){ok=false;break;}
  }
  if(ok){shapes.insert({F,G});need.insert(G);}
 }
 if(!need.empty())spectra(Q,4,C,[&](U f,U n){if(pc(f)==19&&need.contains(f))other[f].push_back(n);});
 for(auto [F,G]:shapes){
  if(!other.contains(G))continue;
  for(U a:high.at(F))for(U b:other.at(G)){
   U z=(a^b^low.at(G)[0]^C[2])&G;
   if(z&(G&-G))z^=G;
   for(U x:{U(0),F^G}){
    U spec=0;tries++;
    for(int y=0;y<32;y++)if((20-2*pc(F&((z|x)^C[y])))%3)spec|=bit(y);
    if(pc(spec&~H)+2*pc(H&~spec)==7)match++;
   }
  }
 }
 printf("disjoint shifted targets; %zu unique weight-19 cost-one phases; exceptional q20 mode: %llu support matches, %zu unsigned layouts, %llu phase attempts, %llu matches\n",
 low.size(),(unsigned long long)total,shapes.size(),(unsigned long long)tries,(unsigned long long)match);
 assert(!match);
}
