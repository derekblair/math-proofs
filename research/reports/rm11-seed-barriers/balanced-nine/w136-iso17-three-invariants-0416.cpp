#include <unordered_set>
#include <bitset>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
constexpr int N=1<<DIM;
using W=array<int,N>;
using L=array<int,17>;
int p(int x){return popcount(unsigned(x))&1;}
W weights(L c){
 W w{};for(int y:c)++w[y];
 for(int b=1;b<N;b*=2)for(int x=0;x<N;x++)if(!(x&b)){
  int A=w[x],B=w[x|b];w[x]=A+B;w[x|b]=A-B;
 }
 for(int i=0;i<N;i++)w[i]=(17-w[i])/2;
 return w;
}
struct Hash {
 size_t operator()(const L &t)const {size_t h=0x14d6c2fe;for(int x:t)h=(h^x)*size_t(1099511628211ULL);return h;}
};
bool iso(const W&a,const W&b,int sa=0,int sb=0){
 // Incorporate the sign character as a low bit of label.
 W aa{},bb{};array<int,36> count{};
 for(int x=0;x<N;x++){aa[x]=a[x]*2+p(x&sa);bb[x]=b[x]*2+p(x&sb);++count[aa[x]];--count[bb[x]];}
 if(any_of(count.begin(),count.end(),[](int n){return n;}))return false;
 for(int x=0;x<N;x++)++count[aa[x]];
 array<int,N>src{0},dst{0};array<bool,N>used{};used[0]=true;
 int levels[DIM]{};
 for(int len=1,d=0;len<N;len*=2,d++){
  int y=-1;
  for(int x=1;x<N;x++)if(!used[x]&&(y<0||count[aa[x]]<count[aa[y]]))y=x;
  assert(y>0);levels[d]=y;
  for(int j=0;j<len;j++){src[len+j]=src[j]^y;used[src[len+j]]=true;}
 }
 auto go=[&](auto self,int d,bitset<N> chosen)->bool{
  if(d==DIM)return true;
  int n=1<<d,x=levels[d];
  for(int y=1;y<N;y++)if(!chosen[y]&&bb[y]==aa[x]){
   bool ok=true;bitset<N> fresh;
   for(int j=0;j<n;j++){
    int c=dst[j]^y;
    if(bb[c]!=aa[src[j]^x]){ok=false;break;}
    dst[n+j]=c;fresh.set(c);
   }
   if(ok&&self(self,d+1,chosen|fresh))return true;
  }
  return false;
 };
 return go(go,0,bitset<N>(1));
}
vector<int> pair_scan_invariant(W w){
 vector<int>a;
 for(int x=1;x<N;x++){
  int lo=100000,hi=-1;
  const int lead=bit_floor(unsigned(x));
  for(int y=1;y<N;y++)if(y!=x&&!(y&lead)){
   int q=w[y],r=w[x^y];if(q>r)swap(q,r);
   int z=q*16+r;lo=min(lo,z);hi=max(hi,z);
  }
  a.push_back(w[x]*4096+lo*16+hi%16);
 }
 sort(a.begin(),a.end());return a;
}
vector<int> invariant(const W &w){
 array<vector<int>,18> idx{};
 for(int x=1;x<N;x++){
  assert(w[x]>=0&&w[x]<=17&&!(w[x]&1));
  idx[w[x]].push_back(x);
 }
 vector<int> ret;ret.reserve(N-1);
 for(int x=1;x<N;x++){
  int lo=-1,hi=-1;
  // The pair encoding q*16+r is lexicographic on these
  // labels: q is even and 0<=r<=16.
  for(int q=0;q<=16&&lo<0;q+=2){
   int best=99;
   for(int y:idx[q])if(y!=x&&w[y^x]>=q)best=min(best,w[y^x]);
   if(best!=99)lo=16*q+best;
  }
  for(int q=16;q>=0&&hi<0;q-=2){
   int best=-1;
   for(int y:idx[q])if(y!=x&&w[y^x]>=q)best=max(best,w[y^x]);
   if(best>=0)hi=16*q+best;
  }
  assert(lo>=0&&hi>=lo);
  ret.push_back(w[x]*4096+lo*16+hi%16);
 }
 sort(ret.begin(),ret.end());
 #ifdef DIFFERENTIAL
 assert(ret==pair_scan_invariant(w));
 #endif
 return ret;
}
using Counts=array<int64_t,N>;
void fwht(Counts &a){
 for(int b=1;b<N;b*=2)for(int x=0;x<N;x++)if(!(x&b)){
  const auto l=a[x],r=a[x|b]; a[x]=l+r;a[x|b]=l-r;
 }
}
vector<int> invariant_convolution(const W &w){
 array<Counts,18> a{}; vector<int> active;
 for(int x=1;x<N;x++)++a[w[x]][x];
 for(int q=0;q<18;q++)if(any_of(a[q].begin(),a[q].end(),[](long long n){return n!=0;})){
  active.push_back(q);fwht(a[q]);
 }
 W lo,hi;lo.fill(100000);hi.fill(-1);
 for(int q:active)for(int r:active)if(q<=r){
  Counts c;
  for(int i=0;i<N;i++)c[i]=a[q][i]*a[r][i];
  fwht(c);
  int z=16*q+r;
  for(int x=1;x<N;x++){
   assert(c[x]>=0&&c[x]%N==0);
   if(c[x]){lo[x]=min(lo[x],z);hi[x]=max(hi[x],z);}
  }
 }
 vector<int> ret;ret.reserve(N-1);
 for(int x=1;x<N;x++){
  assert(hi[x]>=lo[x]);
  ret.push_back(w[x]*4096+16*lo[x]+hi[x]%16);
 }
 sort(ret.begin(),ret.end());
 return ret;
}
#ifdef TEST_INVARIANTS
#include <random>
int main(){
 mt19937 gen(48275+DIM);
 for(int i=0;i<500;i++){
  L x{};
  for(int j=0;j<16;j++)x[16]^=x[j]=int(gen()%N);
  auto w=weights(x);
  auto old=pair_scan_invariant(w);
  assert(invariant(w)==old);
  assert(invariant_convolution(w)==old);
 }
 printf("terminal dimension %d: 500 three-way exact fingerprint comparisons\n",DIM);
}
#else
int main(){
 map<vector<int>,vector<pair<L,W>>> store;
 unordered_set<L,Hash> have;
 char tag[15];int seen=0,uc=0,sc=0;
 while(scanf("%14s",tag)==1){
  if(tag[0]=='t'){long long parents,total,valid,chosen;assert(scanf("%lld%lld%lld%lld",&parents,&total,&valid,&chosen)==4&&chosen==seen);break;}
  assert(tag[0]=='s');++seen;
  L x{};for(int&a:x)assert(scanf("%d",&a)==1&&0<=a&&a<N);
  sort(x.begin(),x.end());if(!have.insert(x).second)continue;
  W w=weights(x);
  auto &V=store[invariant(w)];
  if(any_of(V.begin(),V.end(),[&](const auto &y){return iso(w,y.second);}))continue;
  V.push_back({x,w});++uc;
  vector<int>S;
  if(DIM<9){S.push_back(0);}else for(int a=0;a<N;a++)S.push_back(a);
  sc+=S.size();
  printf("shape");for(int a:x)printf(" %d",a);printf(" %zu",S.size());for(int a:S)printf(" %d",a);puts("");
 }
 printf("terminal %d %d %d\n",seen,uc,sc);
}

#endif
