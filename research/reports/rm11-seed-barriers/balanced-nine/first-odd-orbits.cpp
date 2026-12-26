#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <utility>
#include <vector>
using U=uint32_t;
using Row=std::pair<U,U>;
using Map=std::array<int,32>;
struct Act { Map A; U K; bool operator<(const Act&rhs)const{return std::tie(A,K)<std::tie(rhs.A,rhs.K);} };
static constexpr U basis=0x10117;
static U bit(int x){return U(1)<<x;}
static int chi(int l,int x){return std::popcount(unsigned(l&x))&1;}
static unsigned minusU(U S,U N,U y){unsigned count=0;for(int x=0;x<32;x++)if(S&bit(x))count+=chi(x,y)^int((N>>x)&1);return count;}
static std::vector<Act> stabilize(Row p){
 std::set<Act> out;unsigned affine=0;
 std::vector<int> s;
 for(int x=0;x<32;x++)if(p.first&bit(x))s.push_back(x);
 for(int t:s){
  std::array<int,32> v{};
  auto walk=[&](auto&& self,int h,U span,int l)->void{
   if(h==32){
    U tSup=0,tNeg=0;
    for(int x=0;x<32;x++){
     int z=v[x]^t;
     if(p.first&bit(z)){
      tSup|=bit(x);
      if(((p.second>>z)^(p.second>>t)^chi(l,x))&1)tNeg|=bit(x);
     }
    }
    if(Row{tSup,tNeg}!=p)return;
    affine++;
    Act a;
    for(int x=0;x<32;x++)a.A[v[x]]=x;
    a.K=0;
    for(int x=0;x<32;x++)if(chi(l,a.A[x]))a.K|=bit(x);
    out.insert(a);return;
   }
   for(int x:s){
    int w=x^t;if(span&bit(w))continue;
    U ext=span;
    for(int j=0;j<h;j++){v[h+j]=v[j]^w;ext|=bit(v[h+j]);}
    self(self,2*h,ext,l|((((p.second>>x)^(p.second>>t))&1)?h:0));
   }
  };
  walk(walk,1,1,0);
 }
 printf("affine stabilizer %u induced actions %zu\n",affine,out.size());
 return {out.begin(),out.end()};
}
static Row image(Row p,const Act&a){
 U sup=0,neg=0;
 for(U s=p.first;s;s&=s-1){
  int x=std::countr_zero(s);sup|=bit(a.A[x]);
  if((p.second^a.K)&bit(x))neg|=bit(a.A[x]);
 }
 if(std::popcount(neg)>2)neg^=sup;
 return {sup,neg};
}
int main(int argc,char**argv){
 assert(argc==3);
 Row p={U(std::strtoul(argv[1],nullptr,16)),U(std::strtoul(argv[2],nullptr,16))};
 assert((p.first&basis)==basis&&((p.second&basis)==0));
 auto act=stabilize(p);
 std::set<Row> rows;
 U heavy=0;
 for(int y=1;y<32;y++)if(std::abs(10-2*int(minusU(p.first,0,y)))>=6)heavy|=bit(y);
 unsigned full=0,admitted=0;
 for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int d=b+1;d<32;d++)for(int e=d+1;e<32;e++){
  int f=a^b^d^e;if(f<=e)continue;full++;
  std::array<int,5> s={a,b,d,e,f};U sup=0;
  for(int x:s)sup|=bit(x);
  bool good=true;
  for(U h=heavy;h;h&=h-1)if(minusU(sup,0,std::countr_zero(h))==0)good=false;
  if(!good)continue;
  admitted++;rows.emplace(sup,0);
  for(int x:s)rows.emplace(sup,bit(x));
  for(size_t i=0;i<s.size();i++)for(size_t j=i+1;j<s.size();j++)rows.emplace(sup,bit(s[i])|bit(s[j]));
 }
 assert(full==6293&&rows.size()==admitted*16);
 uint64_t fixed_sum=0;
 if(!std::getenv("SKIP_BURNSIDE")){
  for(const auto&a:act)for(auto r:rows)fixed_sum+=image(r,a)==r;
 }
 std::map<size_t,int> histogram;unsigned orbit_count=0;
 while(!rows.empty()){
  auto o=*rows.begin();
  std::set<Row> orb;
  for(const auto&a:act)orb.insert(image(o,a));
  assert(orb.contains(o));
  for(auto r:orb)assert(rows.erase(r)==1);
  orbit_count++;histogram[orb.size()]++;
  if(std::getenv("PRINT_ORBITS"))printf("%08x %08x %zu\n",o.first,o.second,orb.size());
 }
 if(!std::getenv("SKIP_BURNSIDE")){
  assert(fixed_sum==uint64_t(orbit_count)*act.size());
  printf("Burnside fixed-sum %llu\n",(unsigned long long)fixed_sum);
 }
 printf("%08x/%08x total supports %u singleton %u signed odd orbit count %u\n",p.first,p.second,full,admitted,orbit_count);
 for(auto [k,v]:histogram)printf("%zu:%d ",k,v);
 puts("");
}
