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
 assert(argc==2);
 int type=std::atoi(argv[1]);assert(type>=1&&type<=3);
 U J=1;for(int i=0;i<5;i++)J|=bit(1<<i);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 using Dict=std::map<U,std::set<U>>;
 std::map<std::pair<int,int>,Dict>D;
 auto capture=[&](int w,int k,const std::set<U>* allow=nullptr){
  spectra(J,k,C,[&](U f,U n){if(pc(f)==w&&(!allow||allow->contains(f)))D[{w,k}][f].insert(n);});
 };
 capture(19,2);capture(18,3);capture(17,1);
 std::set<U> Fset,Gset;
 for(auto&[f,_]:D[{19,2}])Fset.insert(f);
 for(auto&[g,_]:D[{17,1}])for(U p=~g;p;p&=p-1)for(U q=p&(p-1);q;q&=q-1){
   Fset.insert(g|bit(std::countr_zero(p))|bit(std::countr_zero(q)));
 }
 if(type==3){
  for(auto&[f,_]:D[{19,2}])for(U p=f;p;p&=p-1)for(U q=p&(p-1);q;q&=q-1)
   Gset.insert(f^bit(std::countr_zero(p))^bit(std::countr_zero(q)));
  capture(17,4,&Gset);capture(19,5,&Fset);
 }
 auto cost=[&](U f,U n){
  U v=0;int m=pc(f);for(int y=0;y<32;y++)if((m-2*pc(f&(n^C[y])))%3)v|=bit(y);
  return pc(v&~J)+2*pc(J&~v);
 };
 const std::set<U> empty;
 auto find=[&](U f,int d)->const std::set<U>&{
  auto i=D.find({pc(f),d});if(i==D.end())return empty;
  auto j=i->second.find(f);return j==i->second.end()?empty:j->second;
 };
 uint64_t shapes=0,joins=0,hits=0,phys=0;
 auto check=[&](std::array<U,4>S,std::array<U,4>N,U core){
  hits++;std::array<int,4>order{0,1,2,3};
  while(true){
   U s[4],n[4];
   for(int i=0;i<4;i++){s[i]=S[order[i]];n[i]=N[order[i]]^(i==3?s[i]&C[31]:0);}
   U x=(n[0]^n[1]^n[2]^n[3])&core;
   assert(x==0||x==core);
   if(x==core)n[0]^=s[0];
   std::vector<int> B;
   for(int x=0;x<32;x++)for(int t=0;t<4;t++){
    int z=0;for(int j=0;j<4;j++)if(s[j]>>x&1)z+=chi(t,j)*(1-2*int((n[j]>>x)&1));
    if(z%3)B.push_back((x<<1)|(t&1)|((t&2)<<5));
   }
   assert(B.size()==21);
   bool ok=true;
   for(int y=1;y<128;y++){
    int a=0,b=0;for(int x:{0,1,2,4,8,16,32,62,64,65})a+=chi(x,y);
    for(int x:B)b+=chi(x,y);
    if(std::abs(a)+std::abs(b)>11){ok=false;break;}
   }
   if(ok){phys++;printf("LIVE");for(int x:B)printf(" %d",x);puts("");}
   if(!std::next_permutation(order.begin(),order.end()))break;
  }
 };
 auto test=[&](std::array<U,4>S,U core){
  shapes++;
  const int limit=(type==3?1:0);
  int minimum[4];
  for(int t=0;t<4;t++)minimum[t]=pc(S[t])==17?1:pc(S[t])==18?3:2;
  U omega=core&C[31],signbit=bit(std::countr_zero(core));
  auto can=[&](U n){return n&signbit?n^core:n;};
  std::array<U,4>N{};
  for(int d=0;d<4;d++){
   auto go=[&](auto&& self,int i,int k,U parity)->void{
    if(i==4){
     U neg=can(parity^omega);U extra=S[d]&~core;
     for(U more=extra;;more=(more-1)&extra){
      U q=neg|more;joins++;
      if(cost(S[d],q)<=k){N[d]=q;check(S,N,core);}
      if(!more)break;
     }
     return;
    }
    if(i==d){self(self,i+1,k,parity);return;}
    for(int a=0;a<=limit;a++){
     int w=minimum[i]+3*a;
     if(w+minimum[d]>k)continue;
     for(U n:find(S[i],w)){
      N[i]=n;self(self,i+1,k-w,parity^(n&core));
     }
    }
   };
   go(go,0,12,0);
  }
 };
 for(U F:Fset){
  if(type==1){
   for(U p=F;p;p&=p-1){U x=bit(std::countr_zero(p));test({F,F,F,F^x},F^x);}
  }else{
   for(U p=F;p;p&=p-1)for(U q=p&(p-1);q;q&=q-1){
    U x=bit(std::countr_zero(p)),y=bit(std::countr_zero(q)),G=F^x^y;
    if(type==2)test({F,F^x,F^y,G},G);
    else test({F,F,G,G},G);
   }
  }
 }
 printf("type %d complete F %zu shapes %llu joins %llu signed %llu full %llu\n",type,Fset.size(),
 (unsigned long long)shapes,(unsigned long long)joins,(unsigned long long)hits,(unsigned long long)phys);
}
