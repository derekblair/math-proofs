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
struct Group{int a,b,as,x,connect,extend;};
vector<pair<int,int>> base(int s,int as){
 vector<pair<int,int>> r;
 for(int t=1;t<=3;t++)if(t!=s){
  int u=6-s-t;
  if(!as)r.emplace_back(u,t);
  else {r.emplace_back(s,t);r.emplace_back(t,t);}
 }
 return r;
}
vector<int> edge(int s,int h){
 vector<int> a;for(int c=1;c<=3;c++)if((s!=c)==bool(h))a.push_back(c);
 return a;
}
vector<array<int,3>> assign(int s,Group g){
 vector<array<int,3>> o;
 if(g.x<0){for(auto[a,b]:base(s,g.as))o.push_back({a,b,0});return o;}
 for(int child=1;child<=3;child++)if(child!=s)
  for(int c:edge(child,g.connect))for(int x:edge(s^child,g.extend))
   for(auto[a,b]:base(c,g.as))o.push_back({a,b,x});
 sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());
 return o;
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
using B=array<uint64_t,16>;
vector<M> ordinary;
vector<int> extra;
array<array<B,4>,13> Allow;
struct RowBits{B options;int size;};
vector<M> cost(vector<Group> const&groups,vector<int> const&hue){
 int n=groups.size();
 vector<vector<B>> P(n);
 for(int g=0;g<n;g++){
  auto&r=groups[g];
  for(auto[a,b,c]:assign(hue[g],r)){
   B W{};
   for(int k=0;k<16;k++)
    W[k]=Allow[r.a][a][k]&Allow[r.b][b][k]&(r.x<0?UINT64_MAX:Allow[r.x][c][k]);
   P[g].push_back(W);
  }
 }
 vector<RowBits> club;
 B initial;initial.fill(UINT64_MAX);initial[15]>>=1;
 auto go=[&](auto const&self,int g,B const&F)->void{
  if(g==n){int size=0;for(auto v:F)size+=popcount(v);club.push_back({F,size});return;}
  for(auto&x:P[g]){
   B T{};for(int i=0;i<16;i++)T[i]=x[i]&F[i];
   self(self,g+1,T);
  }
 };
 go(go,0,initial);
 sort(club.begin(),club.end(),[](auto&a,auto&b){return a.size<b.size;});
 vector<M> Z{M{}};
 for(auto&L:club){
  vector<M>S;
  for(int a=0;a<16;a++)for(auto w=L.options[a];w;w&=w-1)S.push_back(ordinary[a*64+countr_zero(w)]);
  S=small(move(S));
  vector<M>N;
  for(auto&a:Z)for(auto&b:S){M z{};if(conj(a,b,z))N.push_back(z);}
  Z=small(move(N));
  if(Z.empty())break;
 }
 return Z;
}
uint64_t prob(M const&m){
 int n=deg(m), p=0,H=0;
 if(n==0)return denom;if(n==1)return 1u<<20;
 for(int i=0;i<3;i++){if(popcount(m[i])&1)p^=i+1;if(m[i])H|=1<<(i+1);}
 int e=n-2+(p!=0||((n>=3||(n>=2&&getenv("PAIR_HALF")))&&popcount(unsigned(H))==1));
 return (1u<<20)>>e;
}

#include "support.hpp"

int main(int argc,char**argv){
 assert(argc==4);
 vector<pair<int,int>> C;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)
  {
   vector<vector<pair<int,int>>> M={{{0,1},{0,2},{0,3},{0,4},{0,5}},{{0,1},{0,2},{0,3},{0,4},{1,2}},{{0,1},{0,2},{0,3},{0,4},{1,5}},{{0,1},{0,2},{0,3},{1,2},{1,3}},{{0,1},{0,2},{0,3},{1,2},{1,4}},{{0,1},{0,2},{0,3},{1,2},{3,4}},{{0,1},{0,2},{0,3},{1,2},{4,5}},{{0,1},{0,2},{0,3},{1,4},{1,5}},{{0,1},{0,2},{0,3},{1,4},{2,4}},{{0,1},{0,2},{0,3},{1,4},{2,5}},{{0,1},{0,2},{0,3},{1,4},{4,5}},{{0,1},{0,2},{1,2},{3,4},{3,5}},{{0,1},{0,2},{1,3},{2,3},{4,5}},{{0,1},{0,2},{1,3},{2,4},{3,4}},{{0,1},{0,2},{1,3},{2,4},{3,5}}};
   auto bad=M.at(atoi(argv[2]));
   if(find(bad.begin(),bad.end(),pair{a,b})==bad.end())C.emplace_back(a,b);
  }
 constexpr int colors[]={0,2,1,3};
 for(int y=1;y<1024;y++){
  array<int,6>a{};
  for(int i=1;i<6;i++)a[i]=(y>>(2*i-2))&3;
  Row X{};int j=0;
  for(auto[p,q]:C)X[j++]=colors[a[p]^a[q]];
  Patterns.push_back(X);
 }
 for(int j=0;j<Patterns.size();j++)for(int q=0;q<10;q++)for(int u=1;u<=3;u++)
  if(!Patterns[j][q]||Patterns[j][q]==u)Allow[q][u][j>>6]|=1ull<<(j&63);
 int ng=atoi(argv[3]);vector<Group> groups(ng);
 ifstream in(argv[1]);
 size_t terms=0;uint64_t worst=0;int all=0,passed=0,byGeometry=0;
 vector<pair<vector<int>,int>> cases;
 vector<int> work;
 auto shapes=[&](auto const&self,int k)->void{
  if(work.size()==ng){cases.push_back({work,k<2?3:6});return;}
  for(int c=1;c<=min(3,k+1);c++){work.push_back(c);self(self,max(k,c));work.pop_back();}
 };
 shapes(shapes,0);
 for(;;){
  bool ok=true;
  for(auto&g:groups)if(!(in>>g.a>>g.b>>g.as>>g.x>>g.connect>>g.extend)){ok=false;break;}
  if(!ok)break;
  int T=0;
  for(auto&g:groups)T|=1<<g.a|1<<g.b|(g.x<0?0:1<<g.x);
  ordinary.clear();
  for(auto&r:Patterns){
   M m{};int j=0;
   for(int q=0;q<10;q++)if(!(T>>q&1)){int c=r[q];if(c)m[c-1]|=1<<j;++j;}
   ordinary.push_back(m);
  }
  uint64_t sum=UINT64_MAX;
 vector<vector<M>> rescue;
 vector<pair<vector<int>,vector<M>>> events;
 for(auto&[h,n]:cases)events.push_back({h,cost(groups,h)});
 for(int K=0;K<(1<<ng);K++){
  vector<M> E;
  for(auto &[h,Z]:events) {
   vector<int> p{1,2,3};
   do {
    for(auto &mm:Z){
     M m{};for(int i=0;i<3;i++)m[p[i]-1]=mm[i];
     for(int i=0;i<ng;i++)if(K>>i&1)m[p[h[i]-1]-1]|=1<<(10+i-ng);
     E.push_back(m);
    }
   }while(next_permutation(p.begin(),p.end()));
  }
  E=small(move(E));
  uint64_t w=0;for(auto &m:E)w+=prob(m);
  if(w>=denom&&getenv("SUPPORT"))rescue.push_back(E);
  if(w<sum){sum=w;terms=max(terms,E.size());}
 }

  if(getenv("ALL_SCORES")) cout<<"SCORE "<<sum<<endl;
  bool byG=false;
  if(sum>=denom&&getenv("SUPPORT")){
   for(auto&E:rescue)if(supportGate(E,6)){byG=true;break;}
   if(!byG)for(auto&E:rescue)if(supportGate(E,7)){byG=true;break;}
  }
  byGeometry+=byG;
  ++all;passed+=(sum<denom||byG);worst=max(worst,sum);
  if(sum>=denom&&!byG){cout<<"HARD ";for(auto g:groups)
   cout<<g.a<<" "<<g.b<<" "<<g.as<<" "<<g.x<<" "<<g.connect<<" "<<g.extend<<" ";
   cout<<sum<<endl;}
 }
 cout<<"passed "<<passed<<"/"<<all<<" max "<<worst<<" den "<<denom<<" terms "<<terms<<" geometry "<<byGeometry<<endl;
}
