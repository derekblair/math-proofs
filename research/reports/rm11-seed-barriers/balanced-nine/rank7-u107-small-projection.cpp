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
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W){use(0,0);return;}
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

static int affine_rank(U sites){
 if(!sites)return 0;
 int base=std::countr_zero(sites), r=0, piv[5]{};
 for(U s=sites;s;s&=s-1){
  int v=std::countr_zero(s)^base;
  while(v){int j=std::bit_width(unsigned(v))-1;
   if(piv[j])v^=piv[j];else{piv[j]=v;r++;break;}
  }
 }
 return r;
}
using V=std::vector<U>;using A=std::array<int,4>;using Set=std::unordered_set<U>;
using Count=uint64_t;
using Counts=std::array<Count,5>;
static Count choose(unsigned n,unsigned k){
 if(k>n)return 0;
 Count r=1;for(unsigned i=1;i<=k;i++)r=r*(n-i+1)/i;
 return r;
}
// Number of normalized signed spectra; use this only for enumeration order.
static Count effort(int m,int k){
 Count r=0;
 for(int z=0;z<=m&&2*z<=k;z++){
  int a=k-2*z;if(a>32-m)continue;
  int n=m-z+a;
  r+=choose(m,z)*choose(32-m,a)*(Count(1)<<std::max(0,n-1));
 }
 return r;
}
int main(int argc,char**argv){
 assert(argc==10||argc==11);
 int q=std::atoi(argv[1]);assert(q>=6&&q<=20);
 A W{},K{};for(int i=0;i<4;i++){W[i]=std::atoi(argv[2+i]);K[i]=std::atoi(argv[6+i]);}
 for(int j=0;j<4;j++)assert(0<=W[j]&&W[j]<=21&&0<=K[j]&&K[j]<=12);
 assert(std::accumulate(K.begin(),K.end(),0)<=12);
 U H=0,Q=bit(0)|bit(31);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)H|=bit((i==5?0:1<<i)^(j==5?0:1<<j));
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if((std::popcount(unsigned(y&x))&1))C[y]|=bit(x);
 A order{0,1,2,3};
 std::stable_sort(order.begin(),order.end(),[&](int i,int j){return effort(i==0?pc(H):pc(Q),K[i])<effort(j==0?pc(H):pc(Q),K[j]);});
 if(argc==11){ // Reverse equal-effort peripheral channels, independently changing layout visitation.
  std::stable_sort(order.begin(),order.end(),[&](int i,int j){
   auto a=effort(i==0?pc(H):pc(Q),K[i]),b=effort(j==0?pc(H):pc(Q),K[j]);
   return a!=b?a<b:i>j;
  });
 }
 Set storage[4];const Set*d[4]{};
 auto fill=[&](int j,const Set*filter){
  for(int i=0;i<4;i++)if(d[i]&&bool(i)==bool(j)&&W[i]==W[j]&&K[i]==K[j]){d[j]=d[i];return;}
  spectra(j==0?H:Q,K[j],C,[&](U f,U){if(pc(f)==W[j]&&(!filter||filter->contains(f)))storage[j].insert(f);});
  d[j]=&storage[j];
 };
 int anchor=order[0],second=order[1],last=order[3];
 bool pairFirst=q<=15;
 for(int k=0;k<2;k++)fill(order[k],nullptr);
 auto third=[&](U f){if(!d[order[2]])fill(order[2],nullptr);return d[order[2]]->contains(f);};
 Count topology=0;Counts passes{};std::map<U,Count> need;
 auto run=[&](const std::vector<int>&m){
  int u=q-int(m.size());if(u<0)return;
  A w{u,u,u,u};
  for(int s:m)for(int j=0;j<4;j++)w[j]+=s>>j&1;
  if(w!=W)return;
  topology++;V z(m.size());
  if(pairFirst){
   int cnt[4]{};
   for(int s:m)cnt[((s>>anchor)&1)|(((s>>second)&1)<<1)]++;
   for(U F:*d[anchor])for(U G:*d[second]){
    U pool[4]{~(F|G),F&~G,G&~F,F&G};
    if(pc(pool[0])<cnt[0]||pc(pool[1])!=cnt[1]||pc(pool[2])!=cnt[2]||pc(pool[3])!=cnt[3]+u)continue;
    auto go=[&](auto&&self,size_t i)->void{
     if(i==m.size()){
      passes[0]++;passes[1]++;assert(pc(pool[3])==u);
      U occupied=pool[3];for(U x:z)occupied|=x;
      assert(pc(occupied)==q);
      U f[4]{pool[3],pool[3],pool[3],pool[3]};
      for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
      assert(f[anchor]==F&&f[second]==G);
      if(third(f[order[2]])&&affine_rank(occupied)>=5){passes[2]++;need[f[last]]++;}
      return;
     }
     int c=((m[i]>>anchor)&1)|(((m[i]>>second)&1)<<1);
     for(U opt=pool[c];opt;opt&=opt-1){
      U x=opt&-opt;if(i&&m[i]==m[i-1]&&x<=z[i-1])continue;
      z[i]=x;pool[c]^=x;self(self,i+1);pool[c]^=x;
     }
    };go(go,0);
   }
  }else for(U F:*d[anchor]){
   auto go=[&](auto&&self,size_t i,U core,U out)->void{
    if(i==m.size()){
     assert(pc(core)==u);passes[0]++;
     U occupied=core;for(U x:z)occupied|=x;
     assert(pc(occupied)==q);
     U f[4]{core,core,core,core};
     for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
     for(int n=1;n<3;n++){if(n==2?!third(f[order[n]]):!d[order[n]]->contains(f[order[n]]))return;passes[n]++;}
     if(affine_rank(occupied)>=5)need[f[last]]++;return;
    }
    bool in=m[i]>>anchor&1;U options=in?core:out;
    for(;options;options&=options-1){
     U x=options&-options;if(i&&m[i]==m[i-1]&&x<=z[i-1])continue;
     z[i]=x;self(self,i+1,core^(in?x:0),out^(in?0:x));
    }
   };go(go,0,F,~F);
  }
 };
 std::vector<int>m;
 auto enumerate=[&](auto&&self,int extra,int lo)->void{
  if(!extra){run(m);return;}
  if(int(m.size())>=q)return;
  for(int s=lo;s<16;s++){
   int e=pc(s)==1?3:pc(s)-1;
   if(e>extra)continue;
   m.push_back(s);self(self,extra-e,s);m.pop_back();
  }
 };
 enumerate(enumerate,21-q,1);
 if(!need.empty()){
  Set filter;for(auto [f,n]:need)filter.insert(f);
  const U target=last==0?H:Q;
  Count cost=effort(pc(target),K[last]);
  if(filter.size()*(Count(1)<<std::max(0,W[last]-1))*16 < cost){
   for(auto [f,n]:need){
    bool found=false;
    spectra(f,0,C,[&](U g,U){if(pc(g&~target)+2*pc(target&~g)==K[last])found=true;});
    if(found)passes[3]+=n;
   }
  }else{
   fill(last,&filter);
   for(auto [f,n]:need)if(d[last]->contains(f))passes[3]+=n;
  }
 }
 printf("q %d w %d %d %d %d cost %d %d %d %d order %d%d%d%d topology %llu layouts %llu pair %llu triple %llu needed %zu four %llu\n",
 q,W[0],W[1],W[2],W[3],K[0],K[1],K[2],K[3],order[0],order[1],order[2],order[3],
 (unsigned long long)topology,(unsigned long long)passes[0],(unsigned long long)passes[1],(unsigned long long)passes[2],need.size(),(unsigned long long)passes[3]);
}
