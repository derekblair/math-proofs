#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using I=__uint128_t; using U=uint64_t;
std::string dec(I x){std::string s;do{s.push_back(char('0'+x%10));x/=10;}while(x);std::reverse(s.begin(),s.end());return s;}
I parse(std::string s){I z=0;for(char c:s){assert(c>='0'&&c<='9');z=z*10+c-'0';}return z;}
I ipow(U b,int e){I n=1;while(e--)n*=b;return n;}
bool powers_le(U b,int e,I x){
 if(!b)return true;
 I a=1;
 while(e--){if(a>x/b)return false;a*=b;}
 return true;
}
U root(I x,int e){
 U a=(U)std::pow((long double)x,1.0L/e);
 while(powers_le(a+1,e,x))++a;
 while(!powers_le(a,e,x))--a;
 return a;
}
bool perfectPower(I x){
 if(x==1)return true;
 if(x==0)return false;
 I w=x;
 for(int e=2;w>3;e++,w>>=1){
  U a=root(x,e);
  if(a>=2&&ipow(a,e)==x)return true;
 }
 return false;
}
struct Row{I c;int ex;U lo,hi;size_t offset;};
struct Slot{I minus,plus,base;};
struct Roots{std::array<int,5> r{};unsigned cnt=0;};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 const I X=parse(argv[1]);assert(X>=2&&X<=I(1000000000000000000ULL));
 const U B=root(X,4),P=root(X,5)+1;
 std::vector<bool>sf(B+1,true),composite(std::max(P,B)+1,false);
 std::vector<int>prime;
 for(U p=2;p<=std::max(P,B);p++)if(!composite[p]){
  if(p<=P)prime.push_back(p);
  if(p<=B/p)for(U i=p*p;i<=B;i+=p*p)sf[i]=false;
  for(U i=2*p;i<composite.size();i+=p)composite[i]=true;
 }
 std::array<int,3> ex={3,4,5};
 std::array<U,3> mx={root(X,3),B,root(X,5)};
 std::vector<Row> rows;
 std::vector<Slot> values;
 U actual=0;
 for(U a=1;a<=mx[0];a*=2)for(U b=1;b<=mx[1];b*=2)for(U d=1;d<=mx[2];d*=2){
  std::array<U,3> starts={a,b,d};
  I mn=ipow(a,3)*ipow(b,4);
  if(mn>X/ipow(d,5))continue;
  int u=std::max_element(starts.begin(),starts.end())-starts.begin();
  int v=(u+1)%3,w=(u+2)%3;
  std::array<U,3> m={a,b,d};
  for(m[v]=starts[v];m[v]<std::min(2*starts[v],mx[v]+1);m[v]++){
   if(v!=0&&!sf[m[v]])continue;
   I cv=ipow(m[v],ex[v]);
   for(m[w]=starts[w];m[w]<std::min(2*starts[w],mx[w]+1);m[w]++){
    if(w!=0&&!sf[m[w]])continue;
    if(u==0&&std::gcd(m[1],m[2])!=1)continue;
    I c=cv*ipow(m[w],ex[w]);
    if(c>X)continue;
    U lo=starts[u],hi=std::min(2*lo-1,root(X/c,ex[u]));
    if(lo>hi)continue;
    rows.push_back({c,ex[u],lo,hi,values.size()});
    for(m[u]=lo;m[u]<=hi;m[u]++){
     if((u!=0&&!sf[m[u]])||std::gcd(m[1],m[2])!=1){values.push_back({0,0,0});continue;}
     I y=c*ipow(m[u],ex[u]);
     assert(y<=X);
     values.push_back({y>1?y-1:0,y<X?y+1:0,y});++actual;
    }
   }
  }
 }
 U lookups=0,visits=0;
 for(U p:prime){
  std::vector<int> inverse(p);
  inverse[1]=1;
  for(U a=2;a<p;a++)inverse[a]=p-(p/a)*inverse[p%a]%p;
  std::array<std::vector<Roots>,3> table;
  for(int j=0;j<3;j++){
   table[j].resize(p);
   for(U a=1;a<p;a++){
    auto &Q=table[j][ipow(inverse[a],j+3)%p];
    assert(Q.cnt<Q.r.size());
    Q.r[Q.cnt++]=a;
   }
  }
  const U p2=p*p;
  for(const Row&q:rows){
   ++lookups;
   U a=q.c%p;
   if(!a)continue;
   const auto &T=table[q.ex-3];
   for(int sign=0;sign<2;sign++){
    const Roots&r=T[sign?p-a:a];
    for(unsigned j=0;j<r.cnt;j++){
     U v=q.lo+(r.r[j]+p-q.lo%p)%p;
     for(;v<=q.hi;v+=p){
      auto &s=values[q.offset+v-q.lo];
      I &e=sign?s.plus:s.minus;
      if(!e)continue;
      ++visits;
      assert(e%p==0);
      if(e%p2){e=0;continue;}
      do {e/=p;}while(e%p==0);
     }
    }
   }
  }
 }
 std::vector<std::array<I,3>> found;
 for(auto [a,b,c]:values){
  if(perfectPower(a))found.push_back({c-1,c,0});
  if(perfectPower(b))found.push_back({c,c+1,1});
 }
 std::sort(found.begin(),found.end());
 for(auto t:found)std::cout<<dec(t[0])<<" "<<dec(t[1])<<" "<<dec(t[2])<<"\n";
 std::cout<<"X "<<dec(X)<<" endpoints "<<actual<<" rows "<<rows.size()<<" slots "<<values.size()
          <<" primes "<<prime.size()<<" lookups "<<lookups<<" visits "<<visits<<" hits "<<found.size()<<"\n";
}
