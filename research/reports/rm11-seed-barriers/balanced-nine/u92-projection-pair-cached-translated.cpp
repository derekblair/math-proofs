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
static int rank5(U f){
 int o=std::countr_zero(f),r=0,base[5]{};
 for(U p=f;p;p&=p-1)for(int u=std::countr_zero(p)^o;u;){
  int j=std::bit_width(unsigned(u))-1;
  if(base[j])u^=base[j];else{base[j]=u;r++;break;}
 }
 return r;
}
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

static bool canonical_translate(U f){
 const U lo[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
 U labels[32]{f};
 for(int i=0;i<5;i++)for(int j=0;j<(1<<i);j++){
  U v=labels[j];unsigned n=1u<<i;
  labels[j+n]=((v&lo[i])<<n)|((v&~lo[i])>>n);
  if(labels[j+n]<f)return false;
 }
 return true;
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
 int q=std::atoi(argv[1]);assert(q>=6&&q<=21);
 A W{},K{};for(int i=0;i<4;i++){W[i]=std::atoi(argv[2+i]);K[i]=std::atoi(argv[6+i]);}
 for(int j=0;j<4;j++)assert(0<=W[j]&&W[j]<=21&&0<=K[j]&&K[j]<=12);
 assert(std::accumulate(K.begin(),K.end(),0)<=12);
 U H=0,Q=0x360101c8U;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)H|=bit((i==5?0:1<<i)^(j==5?0:1<<j));
 H=Q;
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
  for(int i=0;i<4;i++)if(d[i]&&W[i]==W[j]&&K[i]==K[j]){d[j]=d[i];return;}
  spectra(j==0?H:Q,K[j],C,[&](U f,U){if(pc(f)==W[j]&&(!filter||filter->contains(f)))storage[j].insert(f);});
  d[j]=&storage[j];
 };
 int anchor=order[0],second=order[1],last=order[3];
 int A0[32]{};
 for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,2,4,5,8,16})A0[y]+=1-2*(pc(unsigned(x&y))&1);
 auto unsigned_ok=[&](U core,const V&z,const std::vector<int>&m){
  U occupied=core;for(U v:z)occupied|=v;
  for(int y=1;y<32;y++){
   int u=q-2*pc(occupied&C[y]);
   for(size_t i=0;i<z.size();i++){
    int n=pc(m[i]);
    u+=(n==1?3:n-1)*(z[i]&C[y]?-1:1);
   }
   if(abs(u)+abs(A0[y])>11)return false;
  }
  return rank5(occupied)==5;
 };
 bool pairFirst=true;
 for(int k=0;k<2;k++)fill(order[k],nullptr);
 // Cache feasible mask pairs once per intersection size. Each topology
 // selects a bucket instead of scanning the entire Cartesian product again.
 std::array<std::vector<uint64_t>,33> bucket;
 for(U F:*d[anchor])if(canonical_translate(F))for(U G:*d[second]){
  int i=pc(F&G);
  if(W[anchor]+W[second]-i<=q)bucket[i].push_back((uint64_t(F)<<32)|G);
 }
 std::vector<int> charOrder;for(int y=1;y<32;y++)charOrder.push_back(y);
 std::sort(charOrder.begin(),charOrder.end(),[&](int a,int b){return abs(A0[a])>abs(A0[b]);});
 std::map<std::pair<int,int>,std::map<U,V>> phases;
 auto getPhase=[&](int j,U f)->const V&{
  auto key=std::pair{W[j],K[j]};
  if(K[j]>=5 && j==order[2]){
   auto &d=phases[key];auto i=d.find(f);
   if(i!=d.end())return i->second;
   auto &v=d[f];
   spectra(f,0,C,[&](U g,U,U n){if(pc(g&~Q)+2*pc(Q&~g)==K[j])v.push_back(n);});
   return v;
  }
  if(!phases.contains(key)){
   auto &d=phases[key];
   spectra(Q,K[j],C,[&](U f,U n){if(pc(f)==W[j])d[f].push_back(n);});
  }
  return phases[key][f];
 };
 Count attempted=0,phaseLive=0,full=0;
 auto phaseOk=[&](const U*f,U core){
  const int a=order[0],b=order[1],c=order[2];
  U anchor=core&-core;
  const auto& first=getPhase(a,f[a]);const auto& second=getPhase(b,f[b]);const auto& third=getPhase(c,f[c]);
  U extra=f[last]&~core;
  for(U x:first)for(U y:second)for(U z:third){
   U n=(x^y^z^C[2])&core;
   if(n&anchor)n^=core;
   for(U e=extra;;e=(e-1)&extra){
    U d=n|e,v=0;
    attempted++;
    for(int j=0;j<32;j++)if((W[last]-2*pc(f[last]&(d^C[j])))%3)v|=bit(j);
    if(pc(v&~Q)+2*pc(Q&~v)==K[last]){
     phaseLive++;
     U sign[4];sign[a]=x;sign[b]=y;sign[c]=z;sign[last]=d;
     A order2{0,1,2,3};
     do{
      U N[4],F[4];
      for(int i=0;i<4;i++){F[i]=f[order2[i]];N[i]=sign[order2[i]]^(i==3?f[order2[i]]&C[2]:0);}
      U p=(N[0]^N[1]^N[2]^N[3])&core;assert(p==0||p==core);if(p)N[0]^=F[0];
      int B[21],sz=0;
      for(int u=0;u<32;u++)for(int t=0;t<4;t++){
       int v=0;for(int h=0;h<4;h++)if(F[h]>>u&1)
        v+=(1-2*int(N[h]>>u&1))*(1-2*(pc(unsigned(h&t))&1));
       if(v%3){assert(sz<21);B[sz++]=(u<<2)|t;}
      }
      if(sz!=21)continue;
      bool ok=true;for(int w=1;w<128;w++){
       int u=0,v=0;for(int x:B)u+=1-2*(pc(unsigned(x&w))&1);
       for(int x:{0,4,8,9,10,11,16,20,32,64})v+=1-2*(pc(unsigned(x&w))&1);
       if(abs(u)+abs(v)>11){ok=false;break;}
      }
      if(ok){full++;printf("LIVE");for(int d:B)printf(" %d",d);puts("");}
     }while(std::next_permutation(order2.begin(),order2.end()));
    }
    if(!e)break;
   }
  }
 };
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
   for(uint64_t packed:bucket[cnt[3]+u]){
    U F=packed>>32,G=U(packed);
    U pool[4]{~(F|G),F&~G,G&~F,F&G};
    if(pc(pool[0])<cnt[0]||pc(pool[1])!=cnt[1]||pc(pool[2])!=cnt[2]||pc(pool[3])!=cnt[3]+u)continue;
    auto go=[&](auto&&self,size_t i)->void{
     if(i==m.size()){
      passes[0]++;passes[1]++;assert(pc(pool[3])==u);
      U f[4]{pool[3],pool[3],pool[3],pool[3]};
      for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
      assert(f[anchor]==F&&f[second]==G);
      if(unsigned_ok(pool[3],z,m)){passes[2]++;phaseOk(f,pool[3]);}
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
   if(!canonical_translate(F))continue;
   auto go=[&](auto&&self,size_t i,U core,U out)->void{
    if(i==m.size()){
     assert(pc(core)==u);passes[0]++;
     U f[4]{core,core,core,core};
     for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
     if(!d[second]->contains(f[second]))return;passes[1]++;
     if(unsigned_ok(core,z,m)){passes[2]++;phaseOk(f,core);}
     return;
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
 printf("phase-test %llu shared-parity %llu full %llu\n",(unsigned long long)attempted,(unsigned long long)phaseLive,(unsigned long long)full);
 printf("q %d w %d %d %d %d cost %d %d %d %d order %d%d%d%d topology %llu layouts %llu pair %llu triple %llu needed %zu four %llu\n",
 q,W[0],W[1],W[2],W[3],K[0],K[1],K[2],K[3],order[0],order[1],order[2],order[3],
 (unsigned long long)topology,(unsigned long long)passes[0],(unsigned long long)passes[1],(unsigned long long)passes[2],need.size(),(unsigned long long)passes[3]);
}
