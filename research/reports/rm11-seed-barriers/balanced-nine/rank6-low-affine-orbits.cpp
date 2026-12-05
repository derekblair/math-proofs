#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <utility>
#include <vector>
using U=uint64_t;
using Row=std::pair<U,U>;
static U bit(int x){return U(1)<<x;}
static unsigned charbit(int l,int x){return std::popcount(unsigned(l&x))&1;}
std::set<Row> images(Row p){
 std::vector<int> points;
 for(U b=p.first;b;b&=b-1)points.push_back(std::countr_zero(b));
 std::set<Row> classes;
 for(int o:points){
  std::array<int,64> old{};
  auto go=[&](auto&& self,int h,U span,int phase)->void{
   if(h==64){
    U X=0,N=0;
    for(int y=0;y<64;y++){
     int x=old[y]^o;
     if(p.first&bit(x)){
      X|=bit(y);
      if(((p.second>>x)^(p.second>>o)^charbit(phase,y))&1)N|=bit(y);
     }
    }
    classes.emplace(X,N);return;
   }
   for(int y:points){
    int d=y^o;
    if(span&bit(d))continue;
    U ns=span;
    for(int j=0;j<h;j++){old[j+h]=old[j]^d;ns|=bit(old[j+h]);}
    self(self,2*h,ns,phase|((((p.second>>y)^(p.second>>o))&1)?h:0));
   }
  };
  go(go,1,1,0);
 }
 return classes;
}
int main(){
 std::map<std::pair<int,int>,std::map<Row,U>> groups;
 std::ifstream in("rank6-low-catalog.out");
 std::string l;
 while(std::getline(in,l)){
  if(l.rfind("10 ",0)!=0&&l.rfind("11 ",0)!=0)continue;
  int m,n;U s,b,c;std::istringstream q(l);
  assert(q>>m>>n>>std::hex>>s>>b>>c);
  assert((groups[{m,n}].emplace(Row{s,b},c).second));
 }
 const std::map<std::pair<int,int>,size_t> expect={{{10,28},245},{{10,31},840},{{11,29},3185},{{11,32},47425}};
 assert(groups.size()==expect.size());
 for(auto&[k,rows]:groups){
  assert(rows.size()==expect.at(k));unsigned num=0;
  while(!rows.empty()){
   auto it=rows.begin();auto orb=images(it->first);
   assert(orb.contains(it->first));
   printf("%d %d %016llx %016llx %016llx size %zu\n",k.first,k.second,(unsigned long long)it->first.first,
    (unsigned long long)it->first.second,(unsigned long long)it->second,orb.size());
   for(auto a:orb)assert(rows.erase(a)==1);
   num++;
  }
  printf("orbits %d %d %u\n",k.first,k.second,num);
 }
}
