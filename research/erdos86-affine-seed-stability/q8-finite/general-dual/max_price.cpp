#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
static constexpr int N=4096;
static int kind[N], at[8][12], iso[48][N];
static uint32_t lift[8][N], inds[32];
static int64_t vals[100], tab[32][1024];
static std::vector<uint32_t> sq,deg,p1,p2;
static inline int extract(uint32_t s,uint32_t m){
#ifdef __BMI2__
 return _pext_u32(s,m);
#else
 unsigned r=0;
 for(unsigned t=1;m;t<<=1){unsigned lo=m&(-m);if(s&lo)r|=t;m^=lo;}
 return r;
#endif
}
int main(){
 for(auto &x:vals)std::cin>>x;
 for(auto &x:kind)std::cin>>x;
 for(auto &v:at)for(auto &x:v)std::cin>>x;
 for(int j=0;j<8;++j)for(int x=1;x<N;++x)lift[j][x]=lift[j][x&(x-1)]|(1u<<at[j][__builtin_ctz(x)]);
 for(auto *L:{&sq,&deg,&p1,&p2}){int n;std::cin>>n;for(uint32_t a;n>0;--n){std::cin>>a;L->push_back(a);}}
 for(int j=0;j<48;++j){
  int p[12];for(int &v:p)std::cin>>v;
  for(int m=1;m<N;++m)iso[j][m]=iso[j][m&(m-1)]|(1<<p[__builtin_ctz(m)]);
 }
 for(int j=0;j<32;++j){std::cin>>inds[j];for(auto &x:tab[j])std::cin>>x;}
 if(!std::cin)return 1;
 int conn[8],lf[12],rt[12],t=0,u=0;
 for(int x=0;x<8;++x)for(int i=0;i<4;++i)if(!(x>>i&1)){
  if(i==3)conn[x]=t;
  else{lf[u]=x;rt[u]=x^(1<<i);++u;}++t;
 }
 std::array<uint32_t,256> pass{};
 for(int i=0;i<8;++i)for(int s=0;s<256;++s)if(s>>i&1)pass[s]|=1u<<conn[i];
 std::array<std::vector<uint32_t>,N> legal;
 for(int z=0;z<N;++z)for(int s=0;s<256;++s){
  bool ok=true;
  for(int m=z;m;m&=m-1){int i=__builtin_ctz(m);if(s>>lf[i]&s>>rt[i]&1){ok=false;break;}}
  if(ok)legal[z].push_back(pass[s]);
 }
 std::vector<int>A;
 for(int i=0;i<N;++i)if(kind[i]>=0)A.push_back(i);
 std::array<int64_t,25> mx;mx.fill(std::numeric_limits<int64_t>::min());
 uint64_t pairs=0,marked=0,valid=0;
 for(int a:A){
  bool ok=true;std::vector<int> stabilizer;
  for(int j=0;j<48;++j){
   if(iso[j][a]<a){ok=false;break;}
   if(iso[j][a]==a)stabilizer.push_back(j);
  }
  if(!ok)continue;
  for(int b:A){
   bool ok=true;
   for(int j:stabilizer)if(iso[j][b]<b){ok=false;break;}
   if(!ok)continue;
   ++pairs;uint32_t prefix=lift[6][a]|lift[7][b];
   for(auto cross:legal[a&b]){
    ++marked;uint32_t s=prefix|cross;
    int d[5]={};for(auto v:deg)++d[__builtin_popcount(s&v)];
    // All square-free four-faces are priced, including isolated vertices.
    ++valid;int e=0;for(auto v:sq)e+=!(__builtin_popcount(s&v)&1);
    int64_t w=vals[99]*e;
    for(int j=0;j<5;++j)w+=vals[94+j]*d[j];
    for(auto v:p1)if((s&v)==v)w+=vals[92];
    for(auto v:p2)if((s&v)==v)w+=vals[93];
    for(int j=0;j<8;++j){int k=kind[extract(s,lift[j][N-1])];if(k<0)return 2;w+=vals[k];}
    for(int j=0;j<32;++j)w+=tab[j][extract(s,inds[j])];
    mx[e]=std::max(mx[e],w);
   }
  }
 }
 std::cout<<"marked "<<marked<<"; ordered layer pairs "<<pairs<<"; scored "<<valid<<'\n';
 for(int e=0;e<25;++e)std::cout<<e<<" max "<<mx[e]<<'\n';
}
