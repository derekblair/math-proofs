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
#include <unordered_map>
#include <cstdlib>
#include <numeric>
#include <cmath>
#include <type_traits>
#include <unistd.h>
#include <string>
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

// Enumerate one normalized spectral sign pattern per character orbit.
// Inversion permutes spatial support by XOR-translation. For support-only
// queries it suffices to expand translates after testing the weight.
template<class Fn>
void spectraSupport(U Q,int defect,int want,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W){if(want==0){if constexpr(std::is_invocable_v<Fn,U,U>)use(0,0);else use(0);}return;}
  int x0=std::countr_zero(W),basis[5]{};
  std::vector<int>X;
  for(U t=W&(W-1);t;t&=t-1){
   int x=std::countr_zero(t),y=x^x0;
   for(int j=4;j>=0;j--)if(y>>j&1){
    if(basis[j])y^=basis[j];
    else{basis[j]=y;break;}
   }
   if(y==0)X.push_back(x);  // dependent sign coordinate
  }
  U p=0,n=0,ng=0;
  for(int x=0;x<32;x++){
   int w=((pc(W)-2*pc(W&C[x]))%3+3)%3;
   if(w==1)p|=bit(x);
   if(w==2)n|=bit(x);
  }
  const U low[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
  for(unsigned i=0;i<(1u<<X.size());i++){
   if(i){int x=X[std::countr_zero(i)];U t=bit(x),m=ng&t?~C[x]:C[x],v=~m,z=~(p|n);
    U pp=(z&v)|(n&m),nn=(z&m)|(p&v);p=pp;n=nn;ng^=t;}
   U F=p|n;
   if(pc(F)!=want)continue;
   U shifts[32]{F},signs[32]{n};
   for(int j=0;j<5;j++)for(int k=0;k<(1<<j);k++){
    U f=shifts[k];unsigned n=1u<<j;
    shifts[k+n]=((f&low[j])<<n)|((f&~low[j])>>n);
    if constexpr(std::is_invocable_v<Fn,U,U>){
     U s=signs[k];signs[k+n]=((s&low[j])<<n)|((s&~low[j])>>n);
    }
   }
   for(int k=0;k<32;k++){
    U f=shifts[k];
    if constexpr(std::is_invocable_v<Fn,U,U>){U z=signs[k];use(f,z&(f&-f)?z^f:z);}
    else use(f);
   }
  }
 };
 auto remove=[&](auto&& self,U avail,int n,U kept,int added)->void{
  if(!n){
   auto insert=[&](auto&& self2,U rem,int k,U m)->void{
    if(!k){scan(m);return;}
    while(pc(rem)>=k){U bit=rem&-rem;rem^=bit;self2(self2,rem,k-1,m|bit);}
   };
   insert(insert,~Q,added,kept);return;
  }
  while(pc(avail)>=n){U bit=avail&-avail;avail^=bit;self(self,avail,n-1,kept^bit,added);}
 };
 for(int i=0;i<=std::min(pc(Q),defect/2);i++)
  if(defect-2*i<=32-pc(Q))remove(remove,Q,i,Q,defect-2*i);
}

// Modulate the signs on one fixed spatial support to reach every
// forward-spectrum translate. Weight congruence prunes a whole orbit.
template<class Fn>
void spatialPhases(U W,U target,int defect,const std::array<U,32>&C,Fn use){
 if(!W){if(2*pc(target)==defect)use(0);return;}
 const U first=W&-W;
 int x0=std::countr_zero(W),basis[5]{},rk=0;
 std::vector<int> X;
 for(U t=W&(W-1);t;t&=t-1){
  const int x=std::countr_zero(t);int y=x^x0;
  for(int j=4;j>=0;j--)if(y>>j&1){if(basis[j])y^=basis[j];else{basis[j]=y;rk++;break;}}
  if(!y)X.push_back(x);
 }
 int chir[32]{};
 U changes[32]{};
 for(int k=0;k<32;k++){
  U c=W&C[k];if(c&first)c^=W;
  bool dup=false;for(int j=0;j<k;j++)if(changes[j]==c){dup=true;break;}
  changes[k]=c;chir[k]=!dup;
 }
 assert(std::accumulate(chir,chir+32,0)==1<<rk);
 U p=0,n=0,ng=0;
 for(int x=0;x<32;x++){
  const int w=((pc(W)-2*pc(W&C[x]))%3+3)%3;
  if(w==1)p|=bit(x);if(w==2)n|=bit(x);
 }
 const U low[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
 const int S=pc(target);
 int keep[33];std::fill(keep,keep+33,-1);
 for(int gone=0;gone<=std::min(S,defect/2);gone++){
  const int added=defect-2*gone;
  if(added<=32-S)keep[S-gone+added]=S-gone;
 }
 for(unsigned i=0;i<(1u<<X.size());i++){
  if(i){const int x=X[std::countr_zero(i)];U t=bit(x),m=ng&t?~C[x]:C[x],v=~m,z=~(p|n);
   U pp=(z&v)|(n&m),nn=(z&m)|(p&v);p=pp;n=nn;ng^=t;}
  U G[32]{p|n};int k=keep[pc(G[0])];
  if(k<0)continue;
  for(int j=0;j<5;j++)for(int x=0;x<(1<<j);x++){
   const unsigned z=1u<<j;U g=G[x];G[x+z]=((g&low[j])<<z)|((g&~low[j])>>z);
  }
  for(int x=0;x<32;x++)if(chir[x]&&pc(G[x]&target)==k)use(ng^changes[x]);
 }
}

static bool translates_not_smaller(U f,U bound){
 const U lo[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
 if(f<bound)return false;
 U labels[32]{f};
 for(int i=0;i<5;i++)for(int j=0;j<(1<<i);j++){
  U v=labels[j];unsigned n=1u<<i;
  labels[j+n]=((v&lo[i])<<n)|((v&~lo[i])>>n);
  if(labels[j+n]<bound)return false;
 }
 return true;
}
static std::vector<std::array<int,32>> group;
static bool canonical_translate(U f){
 if(!translates_not_smaller(f,f))return false;
 for(size_t i=1;i<std::size(group);i++){
  U g=0;for(U t=f;t;t&=t-1)g|=bit(group[i][std::countr_zero(t)]);
  if(!translates_not_smaller(g,f))return false;
 }
 return true;
}
using V=std::vector<U>;using A=std::array<int,4>;using Set=std::unordered_set<U>;
// Prefix-indexed sorted uint32 masks, rather than hash nodes.
struct CompactBank {
 V entries;
 std::vector<uint32_t> prefix;
 void set(V v){
  entries=std::move(v);
  std::sort(entries.begin(),entries.end());
  entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
  prefix.resize(65537);
  size_t i=0;
  for(unsigned hi=0;hi<=65536;hi++){
   while(i<entries.size()&&(entries[i]>>16)<hi)++i;
   assert(i<=UINT32_MAX);prefix[hi]=i;
  }
 }
 bool contains(U x)const{
  const unsigned h=x>>16;
  return std::binary_search(entries.begin()+prefix[h],entries.begin()+prefix[h+1],x);
 }
 bool empty()const{return entries.empty();}
 size_t size()const{return entries.size();}
 auto begin()const{return entries.begin();}
 auto end()const{return entries.end();}
};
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
 // Spread a 16-bit quotient mask to bit positions 0,4,...,60.
static uint64_t spread(uint64_t x){
   x=(x|(x<<24))&0x000000ff000000ffULL;
   x=(x|(x<<12))&0x000f000f000f000fULL;
   x=(x|(x<<6))&0x0303030303030303ULL;
   return (x|(x<<3))&0x1111111111111111ULL;
}

static std::array<uint64_t,2> vectorInverse(const U*F,const U*N){
      std::array<uint64_t,2> bm{};
      for(unsigned t=0;t<4;t++){
       U ap=0,an=0;
       for(unsigned h=0;h<4;h++){
        U hn=F[h]&N[h];
        U hp=F[h]&~N[h];
        if(pc(h&t)&1)std::swap(hp,hn);
        const U az=~(ap|an);
        const U pp=(ap&~F[h])|(az&hp)|(an&hn);
        const U nn=(an&~F[h])|(az&hn)|(ap&hp);
        ap=pp;an=nn;
       }
       const U occ=ap|an;
       bm[0]|=spread(occ&0xffffU)<<t;
       bm[1]|=spread(occ>>16)<<t;
      }

 return bm;
}

int main(int argc,char**argv){
 
 assert(argc==11||argc==12);
 FILE* in=fopen(argv[1],"r");assert(in);
 U targets[4]{};
 for(auto &t:targets){unsigned p=0;assert(fscanf(in,"%x",&p)==1);t=p;assert(t);}
 int shift[4]{},omega=0;
 for(int &t:shift){assert(fscanf(in,"%d",&t)==1&&0<=t&&t<32);omega^=t;}
 int shortSites[10]{};
 for(int &t:shortSites)assert(fscanf(in,"%d",&t)==1&&0<=t&&t<128);
 unsigned ng=0;assert(fscanf(in,"%u",&ng)==1&&ng>=1&&ng<=10000);
 group.resize(ng);
 for(auto &g:group){U seen=0;for(int &i:g){assert(fscanf(in,"%d",&i)==1&&0<=i&&i<32);seen|=bit(i);}assert(pc(seen)==32);}
 for(int i=0;i<32;i++)assert(group[0][i]==i);
 // Canonical enumeration and one-step orbit expansion require a
 // genuine closed finite group, not merely valid individual actions.
 const std::set<std::array<int,32>> actionSet(group.begin(),group.end());
 assert(actionSet.size()==group.size());
 for(const auto &g:group)for(const auto &h:group){
  std::array<int,32> comp{};
  for(int i=0;i<32;i++)comp[i]=g[h[i]];
  assert(actionSet.contains(comp));
 }

 fclose(in);
 int q=std::atoi(argv[2]);assert(q>=6&&q<=21);
 A W{},K{};for(int i=0;i<4;i++){W[i]=std::atoi(argv[3+i]);K[i]=std::atoi(argv[7+i]);}
 for(int j=0;j<4;j++)assert(0<=W[j]&&W[j]<=21&&0<=K[j]&&K[j]<=12);
 assert(std::accumulate(K.begin(),K.end(),0)<=12);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if((std::popcount(unsigned(y&x))&1))C[y]|=bit(x);

 // Lift each compatible projected phase through every allowed linear
 // quotient action. For each action recover one compatible tuple of
 // frequency translations; the complete phase search at the representative
 // makes it sufficient to choose one tuple per linear action.
 std::vector<A> mod;
 for(const auto &g:group){
  int M[32]{};
  for(int y=0;y<32;y++)for(int j=0;j<5;j++)if(pc(unsigned(g[1<<j]&y))&1)M[y]|=1<<j;
  std::array<std::vector<int>,4> shifts;
  for(int j=0;j<4;j++)for(int b=0;b<32;b++){
   U a=0;
   for(U f=targets[j];f;f&=f-1)a|=bit(M[std::countr_zero(f)]^b);
   if(a==targets[j])shifts[j].push_back(b);
  }
  bool have=false;
  A answer{};
  for(int a:shifts[0])for(int b:shifts[1])for(int c:shifts[2])for(int d:shifts[3])
   if((a^b^c^d)==(omega^M[omega])&&!have){answer={a,b,c,d};have=true;}
  assert(have);
  mod.push_back(answer);
 }
 auto action=[](U f,const std::array<int,32>&g){
  U h=0;for(U t=f;t;t&=t-1)h|=bit(g[std::countr_zero(t)]);return h;
 };
 const char* warm=std::getenv("RANK7_ROW11_ALT_WARM");
 const U row11[4]{51523684,1392490,1392490,1392490};
 if(warm && !std::equal(targets,targets+4,row11))warm=nullptr;
 constexpr int col[4][5]={{1,2,4,8,16},{1,2,4,8,16},{1,2,4,8,16},{1,2,4,8,16}};
 constexpr int base[4]{0,1,1,1};
 constexpr int shift0[]{0,0,0,0};
 std::array<int,32> liftSupport[4]{};
 if(warm)for(int j=0;j<4;j++){
  U im=0,seen=0;
  for(int x=0;x<32;x++){
   int t=0;for(int k=0;k<5;k++)if(x>>k&1)t^=col[j][k];
   if(row11[base[j]]&bit(x))im|=bit(t^shift0[j]);
   int v=0;for(int k=0;k<5;k++)if(pc(unsigned(x&col[j][k]))&1)v|=1<<k;
   assert(!(seen&bit(v)));seen|=bit(v);liftSupport[j][v]=x;
  }
  assert(im==targets[j]&&seen==~U(0));
 }
 std::array<int,32> singletonHi{};
 std::array<int,31> cuts0{};
 std::iota(cuts0.begin(),cuts0.end(),1);
 for(int y:cuts0){
  int z=0;for(int x:shortSites)z+=1-2*(pc(unsigned((x>>2)&y))&1);
  singletonHi[y]=(32-std::abs(z))/2;
 }
 std::stable_sort(cuts0.begin(),cuts0.end(),[&](int x,int y){return singletonHi[x]<singletonHi[y];});
 // Every nonzero projected site is occupied by at least one physical
 // point. Neither cut side can exceed floor((21 + cap)/2).
 auto supportBound=[&](U f){
  const int w=pc(f);
  for(int y:cuts0){int v=pc(f&C[y]);if(std::max(v,w-v)>singletonHi[y])return false;}
  return true;
 };
 auto warmFill=[&](int j,CompactBank &out){
  std::string ff=std::string(warm)+"/row11-alt-filtered-v1-"+std::to_string(base[j])+"-"+std::to_string(W[j])+"-"+std::to_string(K[j]);
  if(FILE* h=std::fopen(ff.c_str(),"rb")){
   U n=0;assert(std::fread(&n,sizeof(U),1,h)==1&&n<=(1u<<29));V a(n);
   assert(std::fread(a.data(),sizeof(U),n,h)==n&&std::fgetc(h)==EOF);
   std::fclose(h);out.set(std::move(a));return;
  }
  V a;
  {
   std::string f=std::string(warm)+"/row11-alt-bank-v1-"+std::to_string(base[j])+"-"+std::to_string(W[j])+"-"+std::to_string(K[j]);
   if(FILE* h=std::fopen(f.c_str(),"rb")){
    U n=0;assert(std::fread(&n,sizeof(U),1,h)==1&&n<=(1u<<29));
    a.resize(n);assert(std::fread(a.data(),sizeof(U),n,h)==n&&std::fgetc(h)==EOF);
    std::fclose(h);
    for(U m:a)assert(pc(m)==W[j]);
   }else{
    Set uniq;
    spectraSupport(row11[base[j]],K[j],W[j],C,[&](U m){uniq.insert(m);});
    a.assign(uniq.begin(),uniq.end());std::sort(a.begin(),a.end());
    std::string temp=f+".tmp."+std::to_string(getpid());
    FILE* dest=std::fopen(temp.c_str(),"wb");assert(dest);
    U n=a.size();assert(std::fwrite(&n,sizeof(U),1,dest)==1&&std::fwrite(a.data(),sizeof(U),n,dest)==n);
    assert(std::fclose(dest)==0&&std::rename(temp.c_str(),f.c_str())==0);
   }
  }
  V good;
  for(U m:a){U n=action(m,liftSupport[j]);if(supportBound(n))good.push_back(n);}
  std::string temp=ff+".tmp."+std::to_string(getpid());
  FILE* dest=std::fopen(temp.c_str(),"wb");assert(dest);
  U n=good.size();assert(std::fwrite(&n,sizeof(U),1,dest)==1&&std::fwrite(good.data(),sizeof(U),n,dest)==n);
  assert(std::fclose(dest)==0&&std::rename(temp.c_str(),ff.c_str())==0);
  out.set(std::move(good));
 };
 A order{0,1,2,3};
 auto predicted=[&](int i){
  return std::log1p(static_cast<long double>(effort(pc(targets[i]),K[i])))+
         1.35L*(q-W[i])*std::log1p(static_cast<long double>(32-W[i]));
 };
 std::stable_sort(order.begin(),order.end(),[&](int i,int j){return predicted(i)<predicted(j);});
 if(argc==12){ // Reverse equal-effort peripheral channels, independently changing layout visitation.
  std::stable_sort(order.begin(),order.end(),[&](int i,int j){
   auto a=effort(pc(targets[i]),K[i]),b=effort(pc(targets[j]),K[j]);
   return a!=b?a<b:i>j;
  });
 }
 CompactBank storage[4];const CompactBank*d[4]{};
 auto fill=[&](int j,const Set*filter){
  for(int i=0;i<4;i++)if(d[i]&&targets[i]==targets[j]&&W[i]==W[j]&&K[i]==K[j]){d[j]=d[i];return;}
  if(warm&&!filter&&W[j]>9){warmFill(j,storage[j]);d[j]=&storage[j];return;}
  Set cold;
  const Count spatial=choose(32,W[j])*(Count(1)<<std::max(0,W[j]-1));
  if(W[j]<=9 && !filter && spatial/256<effort(pc(targets[j]),K[j])){
   const U lo[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
   auto rec=[&](auto&&self,U rem,int need,U m)->void{
    if(!need){
     if(!canonical_translate(m))return;
     bool have=false;
     spectra(m,0,C,[&](U g,U){
      if(pc(g&~targets[j])+2*pc(targets[j]&~g)==K[j])have=true;
     });
     if(have)for(const auto&g:group){
      U orbit[32]{};
      for(U f=m;f;f&=f-1)orbit[0]|=bit(g[std::countr_zero(f)]);
      for(int a=0;a<5;a++)for(int b=0;b<(1<<a);b++){
       U f=orbit[b];unsigned step=1u<<a;
       orbit[b+step]=((f&lo[a])<<step)|((f&~lo[a])>>step);
      }
      for(U f:orbit)if(supportBound(f))cold.insert(f);
     }
     return;
    }
    while(pc(rem)>=need){U x=rem&-rem;rem^=x;self(self,rem,need-1,m|x);}
   };
   rec(rec,~U(0),W[j],0);
  }else spectraSupport(targets[j],K[j],W[j],C,[&](U f){if((!filter||filter->contains(f))&&supportBound(f))cold.insert(f);});
  storage[j].set(V(cold.begin(),cold.end()));
  d[j]=&storage[j];
 };
 // In high-fibre profiles a small explicit defect layout can
 // avoid searching a huge unconstrained non-anchor bank.
 const Count prefillLimit=q>=19?24000000:680000000;
 for(int j=0;j<4;j++){
  const Count small=choose(32,W[j])*(Count(1)<<std::max(0,W[j]-1));
  if(effort(pc(targets[j]),K[j])<=prefillLimit || (W[j]<=9 && small/256<=250000000))fill(j,nullptr);
 }
 auto actualScore=[&](int j){
  return std::log1p(static_cast<long double>(d[j]?d[j]->size():effort(pc(targets[j]),K[j])))+
         1.7L*(q-W[j])*std::log1p(static_cast<long double>(32-W[j]));
 };
 std::stable_sort(order.begin(),order.end(),[&](int i,int j){
  if(bool(d[i])!=bool(d[j]))return d[i]!=nullptr;
  return actualScore(i)<actualScore(j);
 });
 if(argc==12){
  unsigned seen=0;for(int i=0;i<4;i++){
   const int j=argv[11][i]-'0';assert(0<=j&&j<4); seen|=1u<<j;order[i]=j;
  }
  assert(seen==15 && argv[11][4]=='\0');
 }
 int anchor=order[0],second=order[1],last=order[3];
 int A0[32]{};
 for(int y=0;y<32;y++)for(int x:shortSites)A0[y]+=1-2*(pc(unsigned((x>>2)&y))&1);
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
  return true;
 };
 if(!d[anchor])fill(anchor,nullptr);
 if(d[anchor]->empty()) {
  puts("phase-test 0 shared-parity 0 full 0");
  printf("q %d w %d %d %d %d cost %d %d %d %d empty-anchor %d\n",q,W[0],W[1],W[2],W[3],K[0],K[1],K[2],K[3],anchor);
  return 0;
 }
 const bool pairFirst=d[second]!=nullptr;
 const int third=order[2];
 const bool tripleFirst=pairFirst&&d[third]!=nullptr;
 std::map<std::array<U,3>,std::map<U,V>> phases;
 auto getPhase=[&](int j,U f)->const V&{
  auto key=std::array<U,3>{targets[j],U(W[j]),U(K[j])};
  return phases[key][f];
 };
 struct Record { std::array<U,4> f; U core; };
 std::vector<Record> candidates;
 std::map<std::array<U,3>,Set> needed;
 Count attempted=0,phaseLive=0,full=0;
 // Precompute the allowed amplitude and character bit masks. Testing
 // hardest cuts first is just a permutation of the same inequalities.
 std::array<int,128> cap{};std::array<std::array<uint64_t,2>,128> cutMask{};
 std::vector<int> cuts;
 for(int w=1;w<128;w++){
   int a=0;for(int x:shortSites)a+=1-2*(pc(unsigned(w&x))&1);
   cap[w]=11-abs(a);cuts.push_back(w);
   for(unsigned x=0;x<128;x++)if(pc(x&w)&1)cutMask[w][x/64]|=uint64_t(1)<<(x%64);
 }
 std::stable_sort(cuts.begin(),cuts.end(),[&](int x,int y){return cap[x]<cap[y];});
 struct SupportsHash {
  size_t operator()(const std::array<uint64_t,2>&m)const{
   uint64_t x=m[0]+0x9E3779B97F4A7C15ULL+std::rotl(m[1],23);
   x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;
   x=(x^(x>>27))*0x94D049BB133111EBULL;
   return size_t(x^(x>>31));
  }
 };
 std::unordered_set<std::array<uint64_t,2>,SupportsHash> knownRejected;
 Count repeated=0;
 auto physicalOk=[&](const std::array<uint64_t,2>&m){
   if(knownRejected.contains(m)){repeated++;return false;}
   for(int w:cuts)if(abs(21-2*(std::popcount(m[0]&cutMask[w][0])+std::popcount(m[1]&cutMask[w][1])))>cap[w]){
    if(knownRejected.size()<300000)knownRejected.insert(m);
    return false;
   }
   return true;
 };
 auto phaseOk=[&](const U*f,U core){
  const int a=order[0],b=order[1],c=order[2];
  U anchor=core&-core;
  const auto& first=getPhase(a,f[a]);const auto& second=getPhase(b,f[b]);const auto& third=getPhase(c,f[c]);
  U extra=f[last]&~core;
  const auto &fourth=getPhase(last,f[last]);
  auto normalize=[&](U n){n&=core;if(n&anchor)n^=core;return n;};
  auto liftRaw=[&](U x,U y,U z,U d){
     phaseLive++;
     U sign[4];sign[a]=x;sign[b]=y;sign[c]=z;sign[last]=d;
     for(size_t g=0;g<group.size();g++){
      U mappedF[4],mappedN[4];
      U mappedCore=action(core,group[g]);
      for(int j=0;j<4;j++){
       mappedF[j]=action(f[j],group[g]);
       mappedN[j]=action(sign[j]^(f[j]&C[mod[g][j]]),group[g]);
      }
     A order2{0,1,2,3};
     do{
      bool allowed=true;for(int i=0;i<4;i++)if(targets[i]!=targets[order2[i]])allowed=false;
      if(!allowed)continue;
      U N[4],F[4];
      for(int i=0;i<4;i++){F[i]=mappedF[order2[i]];N[i]=mappedN[order2[i]]^(mappedF[order2[i]]&C[shift[i]]);}
      U p=(N[0]^N[1]^N[2]^N[3])&mappedCore;assert(p==0||p==mappedCore);if(p)N[0]^=F[0];
      const auto bm=vectorInverse(F,N);
      const int sz=std::popcount(bm[0])+std::popcount(bm[1]);
      assert(sz<=21);
      if(sz!=21)continue;
      if(physicalOk(bm)){
       full++;printf("LIVE");
       for(unsigned x=0;x<128;x++)if((bm[x/64]>>(x%64))&1)printf(" %u",x);
       puts("");
      }
     }while(std::next_permutation(order2.begin(),order2.end()));
     }
  };
  auto lift=[&](U x,U y,U z,U d){
   if(core){
    // The old final-channel enumeration fixes the first core sign,
    // not the first sign on its possibly larger channel support.
    if(d&anchor)d^=f[last];
    liftRaw(x,y,z,d);
   }else{
    liftRaw(x,y,z,d);
    if(f[last])liftRaw(x,y,z,d^f[last]);
   }
  };
  const Count nominal=Count(first.size())*second.size()*third.size()*(Count(1)<<pc(extra));
  attempted+=nominal;
  // Count the same normalized fourth-phase trials as the earlier implementation.
  // Each admissible phase tuple is nevertheless reconstructed just once.
  if(!first.empty()&&!second.empty()&&!third.empty()&&!fourth.empty()){
   using Pair=std::array<U,2>;
   const V* Vals[4]{&first,&second,&third,&fourth};
   constexpr int orders[3][4]{{0,1,2,3},{0,2,1,3},{0,3,1,2}};
   int best=0,flip=0;Count bestWork=uint64_t(-1);
   for(int i=0;i<3;i++){
    auto p=orders[i];
    Count a=Count(Vals[p[0]]->size())*Vals[p[1]]->size(),b=Count(Vals[p[2]]->size())*Vals[p[3]]->size();
    if(a+b<bestWork){bestWork=a+b;best=i;flip=a>b?2:0;}
   }
   const int* p=orders[best];
   if(bestWork<nominal && std::min(Count(Vals[p[0]]->size())*Vals[p[1]]->size(),Count(Vals[p[2]]->size())*Vals[p[3]]->size())<=500000){
    std::unordered_map<U,std::vector<Pair>> pairs;
    int i=p[flip], j=p[flip+1], k=p[2-flip], l=p[3-flip];
    for(U X:*Vals[i])for(U Y:*Vals[j])pairs[normalize(X^Y)].push_back({X,Y});
    U signs[4]{};
    for(U X:*Vals[k])for(U Y:*Vals[l]){
     auto m=pairs.find(normalize(X^Y^C[omega]));
     if(m==pairs.end())continue;
     signs[k]=X;signs[l]=Y;
     for(auto e:m->second){
      signs[i]=e[0];signs[j]=e[1];
      lift(signs[0],signs[1],signs[2],signs[3]);
     }
    }
    return;
   }
  }
  if(fourth.empty())return;
  std::unordered_map<U,V> extensions;
  for(U D:fourth)extensions[normalize(D)].push_back(D);
  for(U x:first)for(U y:second)for(U z:third){
   auto m=extensions.find(normalize(x^y^z^C[omega]));
   if(m!=extensions.end())for(U d:m->second)lift(x,y,z,d);
  }
 };
 // The representative test depends only on the anchor mask, not the topology.
 V anchorRepresentatives;
 auto generateAnchors=[&](){
  for(U f:*d[anchor])if(canonical_translate(f))anchorRepresentatives.push_back(f);
 };
 if(!warm) generateAnchors();
 else {
  // Affine maps of the three identical targets are the identity in
  // this projection. The orbit representatives depend on target,
  // spatial weight and exact defect, not on the other channels.
  const std::string fn=std::string(warm)+"/row11-alt-anchor-v1-"+std::to_string(base[anchor])+"-"+std::to_string(W[anchor])+"-"+std::to_string(K[anchor]);
  if(FILE* h=std::fopen(fn.c_str(),"rb")){
   U n=0;assert(std::fread(&n,sizeof(U),1,h)==1 && n<=d[anchor]->size());
   anchorRepresentatives.resize(n);
   assert(std::fread(anchorRepresentatives.data(),sizeof(U),n,h)==n&&std::fgetc(h)==EOF);
   std::fclose(h);
   for(U f:anchorRepresentatives)assert(d[anchor]->contains(f)&&pc(f)==W[anchor]);
  }else{
   generateAnchors();
   std::string tmp=fn+".tmp."+std::to_string(getpid());
   FILE* dest=std::fopen(tmp.c_str(),"wb");assert(dest);
   const U n=anchorRepresentatives.size();
   assert(std::fwrite(&n,sizeof(U),1,dest)==1&&std::fwrite(anchorRepresentatives.data(),sizeof(U),n,dest)==n);
   assert(std::fclose(dest)==0&&std::rename(tmp.c_str(),fn.c_str())==0);
  }
 }
 // Relabel only channels with identical target, weight and exact defect.
 std::vector<std::array<int,16>> topoPerms;
 A p4{0,1,2,3};
 do {
  bool same=true;
  for(int j=0;j<4;j++)if(targets[j]!=targets[p4[j]]|| W[j]!=W[p4[j]] || K[j]!=K[p4[j]])same=false;
  if(!same)continue;
  std::array<int,16> perm{};
  for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>p4[j]&1)perm[m]|=1<<j;
  topoPerms.push_back(perm);
 }while(std::next_permutation(p4.begin(),p4.end()));
 Count topology=0;Counts passes{};std::map<U,Count> need;
 const size_t chunk=std::getenv("RANK7_CHUNK")?std::strtoull(std::getenv("RANK7_CHUNK"),nullptr,10):750000;
 assert(chunk>0);
 auto flush=[&](){
  if(candidates.empty())return;
 using Key=std::array<U,3>;
 std::array<Key,4> keys{};for(int j=0;j<4;j++)keys[j]={targets[j],U(W[j]),U(K[j])};
 std::vector<Key> pipeline;
 for(auto& [key,masks]:needed)pipeline.push_back(key);
 auto pred=[&](const Key& k){
  auto [q,w,t]=k;
  unsigned b=1;for(int j=0;j<4;j++)if(keys[j]==k&&!d[j])b=0;
  const Count direct=needed[k].size()*(Count(1)<<std::max(0,int(w)-1));
  return std::make_pair(b,std::min(direct,effort(pc(q),t)));
 };
 std::stable_sort(pipeline.begin(),pipeline.end(),[&](const Key& a,const Key& b){return pred(a)<pred(b);});
 for(const Key&key:pipeline){
  if(candidates.empty())break;
  auto [target,w,k]=key;
  Set masks;
  for(auto& r:candidates)for(int j=0;j<4;j++)if(keys[j]==key)masks.insert(r.f[j]);
  auto &D=phases[key];
  // Translating a spatial support modulates its Fourier transform
  // by a nonzero character, so every Fourier support and defect
  // is unchanged. Normalize back at each translated first site.
  const U low[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
  auto translate=[&](U f,unsigned x){
   for(int i=0;i<5;i++)if(x>>i&1){unsigned n=1u<<i; f=((f&low[i])<<n)|((f&~low[i])>>n);}
   return f;
  };
  // Keep one concrete reverse action for each distinct support in
  // a required orbit. Each admissible action after target modulation
  // maps the complete phase bank bijectively to its image.
  struct Lift { U mask; unsigned g,x; };
  std::map<U,std::vector<Lift>> spatialOrbits;
  Set visited;
  int chan=0;while(keys[chan]!=key)++chan;
  for(U f:masks)if(!visited.contains(f)){
   auto &o=spatialOrbits[f];
   for(unsigned g=0;g<group.size();g++){
    U h=action(f,group[g]);
    for(unsigned x=0;x<32;x++){
     U m=translate(h,x);
     if(masks.contains(m)&&visited.insert(m).second)o.push_back({m,g,x});
    }
   }
  }
  assert(visited.size()==masks.size());
  if(effort(pc(target),k)/16>spatialOrbits.size()*(Count(1)<<std::max(0,int(w)-1))*4){
   for(auto&[f,orbit]:spatialOrbits)spatialPhases(f,target,k,C,[&](U n){
    for(auto [m,j,x]:orbit){
     U nn=translate(action(n^(f&C[mod[j][chan]]),group[j]),x);
     if(nn&(m&-m))nn^=m;
     D[m].push_back(nn);
    }
   });
  }else{
   spectraSupport(target,k,w,C,[&](U f,U n){if(masks.contains(f))D[f].push_back(n);});
   for(auto&[f,v]:D){std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());}
  }
  std::erase_if(candidates,[&](const Record& r){
   for(int j=0;j<4;j++)if(keys[j]==key){
    auto it=D.find(r.f[j]);
    if(it==D.end()||it->second.empty())return true;
   }
   return false;
  });
 }
 for(auto &r:candidates)phaseOk(r.f.data(),r.core);
  candidates.clear();needed.clear();phases.clear();
 };
 auto addCandidate=[&](std::array<U,4> f,U core){
  candidates.push_back({f,core});
  for(int k=0;k<4;k++){int j=order[k];needed[{targets[j],U(W[j]),U(K[j])}].insert(f[j]);}
  if(candidates.size()>=chunk)flush();
 };
 auto run=[&](const std::vector<int>&m){
  int u=q-int(m.size());if(u<0)return;
  A w{u,u,u,u};
  for(int s:m)for(int j=0;j<4;j++)w[j]+=s>>j&1;
  if(w!=W)return;
  for(const auto& perm:topoPerms){
   std::vector<int> image;for(int i:m)image.push_back(perm[i]);
   std::sort(image.begin(),image.end());if(image<m)return;
  }
  topology++;V z(m.size());
  // Necessary signed-cut intervals using only the membership bins.
  // In each bin, the positions of its listed multiplicities can vary but
  // their multiset is fixed (unused positions have multiplicity zero).
  std::array<int,31> priority{};
  std::iota(priority.begin(),priority.end(),1);
  std::stable_sort(priority.begin(),priority.end(),[&](int x,int y) {
   return std::abs(A0[x])>std::abs(A0[y]);
  });
  auto cutRange=[&](const U* masks,const int (*counts)[5],int size){
   for(int idx=0;idx<8;idx++){
    const int y=priority[idx],cap=11-std::abs(A0[y]);
    int lo=0,hi=0;
    for(int b=0;b<size;b++){
     const int total=pc(masks[b]),neg=pc(masks[b]&C[y]);
     int sum=0,L=neg,H=total-neg;
     for(int w=0;w<=4;w++)sum+=w*counts[b][w];
     int nonzero=counts[b][1]+counts[b][2]+counts[b][3]+counts[b][4];
     assert(total>=nonzero);
     L=std::max(0,L-(total-nonzero)); H=std::max(0,H-(total-nonzero));
     for(int w=1;w<=4;w++){
      int l=std::min(L,counts[b][w]),h=std::min(H,counts[b][w]);
      lo+=l*w;L-=l;hi-=h*w;H-=h;
     }
     hi+=sum;
    }
    if(21-2*lo<-cap || 21-2*hi>cap)return false;
   }
   // Each half sum/difference of two cut coefficients has site
   // coefficients in {-1,0,1}. Optimizing independently on each
   // membership bin gives a necessary interval by rearrangement.
   int scannedPairs=0;
   for(int i=0;i<8 && scannedPairs<10;i++)for(int j=i+1;j<8 && scannedPairs<10;j++){
    int u0=priority[i],v0=priority[j];
    const int cap=(22-std::abs(A0[u0])-std::abs(A0[v0]))/2;
    if(cap>6)continue;
    ++scannedPairs;
    for(bool minus:{false,true}){
     U v=minus?~C[v0]:C[v0],u=C[u0];
     const U plus=~(u|v),neg=u&v;
     int lo=0,hi=0;
     for(int b=0;b<size;b++){
      const int total=pc(masks[b]),p=pc(masks[b]&plus),n=pc(masks[b]&neg);
      const int zero=total-counts[b][1]-counts[b][2]-counts[b][3]-counts[b][4];
      assert(zero>=0);
      auto bottom=[&](int k){
       k=std::max(0,k-zero);int sum=0;
       for(int w=1;w<=4;w++){int z=std::min(k,counts[b][w]);sum+=w*z;k-=z;}
       return sum;
      };
      auto top=[&](int k){
       int sum=0;
       for(int w=4;w>=1;w--){int z=std::min(k,counts[b][w]);sum+=w*z;k-=z;}
       return sum;
      };
      lo+=bottom(p)-top(n);
      hi+=top(p)-bottom(n);
     }
     if(lo>cap||hi<-cap)return false;
    }
   }
   return true;
  };

  int multiplicity1[2][5]{}; multiplicity1[1][1]=u;
  for(int s:m)multiplicity1[s>>anchor&1][pc(s)==1?4:pc(s)]++;
  if(pairFirst){
   int cnt[4]{};
   int cnt3[8]{};
   auto bin3=[&](int s){return ((s>>anchor)&1)|(((s>>second)&1)<<1)|(((s>>third)&1)<<2);};
   for(int s:m){auto j=bin3(s);cnt[j&3]++;cnt3[j]++;}
   int multiplicity2[4][5]{},multiplicity3[8][5]{};
   multiplicity2[3][1]=multiplicity3[7][1]=u;
   for(int s:m){
    int j=bin3(s); const int k=pc(s)==1?4:pc(s);
    multiplicity2[j&3][k]++;multiplicity3[j][k]++;
   }

   auto examine=[&](U F,U G){
    U pool[4]{~(F|G),F&~G,G&~F,F&G};
    if(pc(pool[0])<cnt[0]||pc(pool[1])!=cnt[1]||pc(pool[2])!=cnt[2]||pc(pool[3])!=cnt[3]+u)return;
    if(!cutRange(pool,multiplicity2,4))return;
    if(tripleFirst){
     auto see=[&](U H){
      U a[8]{};
      for(int j=0;j<4;j++){
       a[j]=pool[j]&~H;a[j+4]=pool[j]&H;
       if(pc(a[j+4])!=cnt3[j+4]+(j==3?u:0))return;
       if(pc(a[j])<cnt3[j]||(j&&pc(a[j])!=cnt3[j]))return;
      }
      if(!cutRange(a,multiplicity3,8))return;
      // Full membership can also be a four-point exceptional fibre.
      // Use the complete placement loop in that case to choose which
      // full-mask sites are exceptional and which are singleton core.
      if(d[last] && std::find(m.begin(),m.end(),15)==m.end()){
       int lastCount[8]{},offCount[8]{};
       for(int l:m)(l>>last&1?lastCount:offCount)[bin3(l)]++;
       lastCount[7]+=u;
       auto finalMask=[&](U J){
        U core=a[7]&J;
        for(int j=0;j<8;j++){
         if(pc(a[j]&J)!=lastCount[j])return;
         if(j==0?pc(a[j]&~J)<offCount[j]:pc(a[j]&~J)!=offCount[j])return;
        }
        U unused[16];
        for(int i=0;i<16;i++)unused[i]=a[bin3(i)]&(i>>last&1?J:~J);
        for(size_t k=0;k<m.size();k++){
         U &t=unused[m[k]];assert(t);z[k]=t&-t;t^=z[k];
        }
        assert(pc(core)==u);
        passes[0]++;passes[1]++;
        if(unsigned_ok(core,z,m)){
         passes[2]++;
         std::array<U,4> f{};f[anchor]=F;f[second]=G;f[third]=H;f[last]=J;
         addCandidate(f,core);
        }
       };
       Count modes=1;
       for(int j=0;j<8;j++)modes*=choose(pc(a[j]),lastCount[j]);
       if(modes<d[last]->size()){
        auto pick=[&](auto&&self,int j,U rem,int n,U J)->void{
         if(n==0){
          if(j==7){if(d[last]->contains(J))finalMask(J);}
          else self(self,j+1,a[j+1],lastCount[j+1],J);
          return;
         }
         while(pc(rem)>=n){U x=rem&-rem;rem^=x;self(self,j,rem,n-1,J|x);}
        };
        pick(pick,0,a[0],lastCount[0],0);
       }else for(U J:*d[last])finalMask(J);
       return;
      }
      auto walk=[&](auto&&self,size_t i)->void{
       if(i==m.size()){
        passes[0]++;passes[1]++;assert(pc(a[7])==u);
        U f[4]{a[7],a[7],a[7],a[7]};
        for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
        assert(f[anchor]==F&&f[second]==G&&f[third]==H);
        if(unsigned_ok(a[7],z,m)){
         passes[2]++;
         addCandidate({f[0],f[1],f[2],f[3]},a[7]);
        }
        return;
       }
       int j=bin3(m[i]);
       for(U opt=a[j];opt;opt&=opt-1){
        U x=opt&-opt;if(i&&m[i]==m[i-1]&&x<=z[i-1])continue;
        z[i]=x;a[j]^=x;self(self,i+1);a[j]^=x;
       }
      };walk(walk,0);
     };
     Count modes=1;for(int j=0;j<4;j++)modes*=choose(pc(pool[j]),cnt3[j+4]+(j==3?u:0));
     if(modes<d[third]->size()){
      auto pick=[&](auto&&self,int j,U rem,int n,U H)->void{
       if(n==0){
        if(j==3){if(d[third]->contains(H))see(H);}
        else self(self,j+1,pool[j+1],cnt3[j+5]+(j==2?u:0),H);
        return;
       }
       while(pc(rem)>=n){U x=rem&-rem;rem^=x;self(self,j,rem,n-1,H|x);}
      };
      pick(pick,0,pool[0],cnt3[4],0);
     }else for(U H:*d[third])see(H);
     return;
    }
    auto go=[&](auto&&self,size_t i)->void{
     if(i==m.size()){
      passes[0]++;passes[1]++;assert(pc(pool[3])==u);
      U f[4]{pool[3],pool[3],pool[3],pool[3]};
      for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
      assert(f[anchor]==F&&f[second]==G);
      if(unsigned_ok(pool[3],z,m)){
       passes[2]++;
       addCandidate({f[0],f[1],f[2],f[3]},pool[3]);
      }
      return;
     }
     int c=((m[i]>>anchor)&1)|(((m[i]>>second)&1)<<1);
     for(U opt=pool[c];opt;opt&=opt-1){
      U x=opt&-opt;if(i&&m[i]==m[i-1]&&x<=z[i-1])continue;
      z[i]=x;pool[c]^=x;self(self,i+1);pool[c]^=x;
     }
    };go(go,0);
   };
   for(U F:anchorRepresentatives){
    U first[2]{~F,F};if(!cutRange(first,multiplicity1,2))continue;
    if(choose(pc(F),cnt[1])*choose(32-pc(F),cnt[2])<d[second]->size()){
     auto add=[&](auto&&self,U avail,int n,U G)->void{
      if(!n){if(d[second]->contains(G))examine(F,G);return;}
      while(pc(avail)>=n){U x=avail&-avail;avail^=x;self(self,avail,n-1,G|x);}
     };
     auto del=[&](auto&&self,U avail,int n,U G)->void{
      if(!n){add(add,~F,cnt[2],G);return;}
      while(pc(avail)>=n){U x=avail&-avail;avail^=x;self(self,avail,n-1,G^x);}
     };
     del(del,F,cnt[1],F);
    }else for(U G:*d[second])examine(F,G);
   }
  }else for(U F:anchorRepresentatives){
   U first[2]{~F,F};if(!cutRange(first,multiplicity1,2))continue;
   auto go=[&](auto&&self,size_t i,U core,U out)->void{
    if(i==m.size()){
     assert(pc(core)==u);passes[0]++;
     U f[4]{core,core,core,core};
     for(size_t k=0;k<m.size();k++)for(int j=0;j<4;j++)if(m[k]>>j&1)f[j]|=z[k];
     if(unsigned_ok(core,z,m)){
      passes[2]++;
      addCandidate({f[0],f[1],f[2],f[3]},core);
     }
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
 flush();
 if(!need.empty()){
  Set filter;for(auto [f,n]:need)filter.insert(f);
  const U target=targets[last];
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
 fprintf(stderr,"physical-cache records %zu repeated %llu\n",knownRejected.size(),(unsigned long long)repeated);
 printf("phase-test %llu shared-parity %llu full %llu\n",(unsigned long long)attempted,(unsigned long long)phaseLive,(unsigned long long)full);
 printf("q %d w %d %d %d %d cost %d %d %d %d order %d%d%d%d topology %llu layouts %llu pair %llu triple %llu needed %zu four %llu\n",
 q,W[0],W[1],W[2],W[3],K[0],K[1],K[2],K[3],order[0],order[1],order[2],order[3],
 (unsigned long long)topology,(unsigned long long)passes[0],(unsigned long long)passes[1],(unsigned long long)passes[2],need.size(),(unsigned long long)passes[3]);
 return 0;
}
