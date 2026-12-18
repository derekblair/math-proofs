#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint16_t;
using M=array<U,3>;
using Row=array<int,13>;
constexpr uint64_t denom=3*(1u<<20);
vector<Row> Patterns;
struct Group{int a,b,as;};
vector<pair<int,int>> assign(int s,int as){
 vector<pair<int,int>> r;
 for(int t=1;t<=3;t++)if(t!=s){
  int u=6-s-t;
  if(!as)r.emplace_back(u,t);
  else {r.emplace_back(s,t);r.emplace_back(t,t);}
 }
 return r;
}
bool le(M const&a,M const&b){
 for(int i=0;i<3;i++)if(a[i]&~b[i])return false;
 return true;
}
int deg(M const&x){int z=0;for(auto v:x)z+=popcount(v);return z;}
bool conj(M const&a,M const&b,M&z){
 for(int i=0;i<3;i++){
  if(a[i]&U(b[(i+1)%3]|b[(i+2)%3]))return false;
  z[i]=a[i]|b[i];
 }
 return true;
}
vector<M> small(vector<M> S){
 sort(S.begin(),S.end(),[](auto&a,auto&b){return pair{deg(a),a}<pair{deg(b),b};});
 S.erase(unique(S.begin(),S.end()),S.end());
 vector<M> R;
 for(auto &a:S){
  bool x=false;
  for(auto&b:R)if(le(b,a)){x=true;break;}
  if(!x)R.push_back(a);
 }
 return R;
}
pair<uint64_t,size_t> cost(array<Group,3> const& groups,array<int,3> hue){
 struct Pat{array<int,6> leaf;M rest;};
 vector<Pat> v;
 int K=0;for(auto&g:groups)K|=(1<<g.a)|(1<<g.b);
 for(auto&row:Patterns){
  M m{};int j=0;
  for(int i=0;i<13;i++)if(!(K>>i&1)){
   int z=row[i];if(z)m[z-1]|=1<<j;
   ++j;
  }
  assert(j==7);
  Pat q{};q.rest=m;
  for(int k=0;k<3;k++)q.leaf[2*k]=row[groups[k].a],q.leaf[2*k+1]=row[groups[k].b];
  v.push_back(q);
 }
 vector<vector<M>> clubs;
 for(auto[a,b]:assign(hue[0],groups[0].as))for(auto[c,d]:assign(hue[1],groups[1].as))for(auto[e,f]:assign(hue[2],groups[2].as)){
  array<int,6> W{a,b,c,d,e,f};vector<M> Z;
  for(auto &p:v){
   bool ok=true;
   for(int j=0;j<6;j++)if(p.leaf[j]&&p.leaf[j]!=W[j])ok=false;
   if(ok)Z.push_back(p.rest);
  }
  clubs.push_back(small(move(Z)));
 }
 sort(clubs.begin(),clubs.end(),[](auto&a,auto&b){return a.size()<b.size();});
 vector<M> Z{M{}};
 for(auto&L:clubs){
  vector<M>N;
  for(auto&a:Z)for(auto&b:L){M z{};if(conj(a,b,z))N.push_back(z);}
  Z=small(move(N));
  if(Z.empty())break;
 }
 uint64_t ans=0;
 for(auto &m:Z){
  int n=3,p=hue[0]^hue[1]^hue[2],H=(1<<hue[0])|(1<<hue[1])|(1<<hue[2]);
  for(int i=0;i<3;i++){
   n+=popcount(m[i]);
   if(popcount(m[i])&1)p^=i+1;
   if(m[i])H|=1<<(i+1);
  }
  int e=n-2+(p!=0||(n>=3&&popcount(unsigned(H))==1));
  ans+=(1u<<20)>>e;
 }
 return {ans,Z.size()};
}
int main(int argc,char**argv){
 assert(argc==3);
 vector<pair<int,int>> C;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)
  if((a||b!=1) && (atoi(argv[2]) ? a!=2||b!=3 : a||b!=2)) C.emplace_back(a,b);
 constexpr int colors[]={0,2,1,3};
 for(int y=1;y<1024;y++){
  array<int,6>a{};
  for(int i=1;i<6;i++)a[i]=(y>>(2*i-2))&3;
  Row X{};int j=0;
  for(auto[p,q]:C)X[j++]=colors[a[p]^a[q]];
  Patterns.push_back(X);
 }
 ifstream in(argv[1]);
 array<Group,3> g;
 size_t terms=0;
 uint64_t worst=0;int n=0,p=0;
 while(in>>g[0].a>>g[0].b>>g[0].as>>g[1].a>>g[1].b>>g[1].as>>g[2].a>>g[2].b>>g[2].as){
  uint64_t w=0;
  array<pair<array<int,3>,int>,5> test{{{{1,1,1},3},{{1,1,2},6},{{1,2,1},6},{{1,2,2},6},{{1,2,3},6}}};
  for(auto [L,x]:test){auto [a,z]=cost(g,L);w+=x*a;terms=max(terms,z);}
  worst=max(worst,w);++n;p+=(w<denom);
  if(w>=denom){cout<<"HARD ";for(auto q:g)cout<<q.a<<" "<<q.b<<" "<<q.as<<" ";cout<<w<<endl;}
 }
 cout<<"passed "<<p<<"/"<<n<<" max "<<worst<<" den "<<denom<<" terms "<<terms<<endl;
}
