#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <utility>
#include <vector>
using U=unsigned __int128;
using Row=std::pair<U,U>;
static U bit(int x){return U(1)<<x;}
static int c(U a){return std::popcount(uint64_t(a))+std::popcount(uint64_t(a>>64));}
static int w(U s,U neg,int y){
 int z=0;for(int x=0;x<128;x++)if(s&bit(x))z+=1-2*((std::popcount(unsigned(x&y))&1)^int((neg>>x)&1));
 return z;
}
static U mask(Row s){
 U q=0;for(int i=0;i<128;i++)if(w(s.first,s.second,i)%3)q|=bit(i);return q;
}
static void print(U v){printf("%016llx%016llx",(unsigned long long)(v>>64),(unsigned long long)v);}
static std::set<Row> normalize(Row s){
 std::vector<int> points;
 for(int i=0;i<128;i++)if(s.first&bit(i))points.push_back(i);
 std::set<Row> o;
 for(int anchor:points){
  std::array<int,128> v{};
  auto go=[&](auto&& self,int h,U span,int phase)->void{
   if(h==128){
    U A=0,B=0;
    for(int x=0;x<128;x++)if(s.first&bit(v[x]^anchor)){
     A|=bit(x);
     if(((s.second>>(v[x]^anchor))^(s.second>>anchor)^std::popcount(unsigned(phase&x)))&1)
      B|=bit(x);
    }
    o.emplace(A,B);return;
   }
   for(int y:points){
    int d=y^anchor;if(span&bit(d))continue;
    U ext=span;
    for(int x=0;x<h;x++){v[x+h]=v[x]^d;ext|=bit(v[x+h]);}
    self(self,2*h,ext,phase|((((s.second>>y)^(s.second>>anchor))&1)?h:0));
   }
  };
  go(go,1,1,0);
 }
 return o;
}
int main(){
 U A=1;for(int i=1;i<128;i*=2)A|=bit(i);
 std::map<Row,U> rows;
 for(int x=0;x<128;x++)if(!(A&bit(x)))for(int y=x+1;y<128;y++)if(!(A&bit(y)))
  for(int m=0;m<4;m++){
   Row s={A|bit(x)|bit(y),((m&1)?bit(x):0)|((m&2)?bit(y):0)};
   assert(rows.emplace(s,mask(s)).second);
  }
 assert(rows.size()==28560);
 unsigned orbits=0;
 while(!rows.empty()){
  auto [s,v]=*rows.begin();
  auto o=normalize(s);
  assert(o.contains(s));
  for(auto q:o){assert(c(rows.at(q))==c(v));rows.erase(q);}
  printf("%d ",c(v));print(s.first);printf(" ");print(s.second);printf(" ");print(~v);printf(" %zu\n",o.size());
  fflush(stdout);orbits++;
 }
 assert(orbits==27);
 printf("signed orbits %u\n",orbits);
}
