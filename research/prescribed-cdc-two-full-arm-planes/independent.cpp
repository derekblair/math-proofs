#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using R=array<uint32_t,7>;
using P=array<int,6>;
int cut;
vector<pair<int,int>> edges;
int label(int i,int j){
 if(i==j)return 0;
 if(i>j)swap(i,j);
 if(cut&&((i<cut)==(j<cut)))return 1;
 return 2+ (find(edges.begin(),edges.end(),pair{i,j})-edges.begin()) - (cut==0);
}
vector<int> atoms(uint32_t x){
 vector<int> v;for(int i=0;i<=16;i++)if(x>>i&1)v.push_back(i);return v;
}
uint32_t products(uint32_t x,uint32_t y,int r=0){
 uint32_t m=0;
 for(int i:atoms(x))for(int j:atoms(y)){
  set<int> t;for(int q:{i,j,r})if(q)t.insert(q);
  if(t.contains(16)||t.size()>1)return 1U<<16;
  m|=t.empty()?1U:1U<<*t.begin();
 }
 return m;
}
uint32_t red(uint32_t m){
 if(m>>16&1)return 1U<<16;
 return m>1?m&~1U:m;
}
R combine(R const&a,R const&b){
 R v{};
 for(int i=0;i<6;i++)v[i]=red(products(a[i],b[6])|products(b[i],a[6]));
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)v[6]|=products(a[i],b[j],label(i,j));
 v[6]=red(v[6]);return v;
}
int support(R const&a){int z=0;for(int i=0;i<6;i++)if(a[i])z|=1<<i;return z;}
bool closed(R const&a){return a[6]>>16&1;}
bool open(R const&a){for(int i=0;i<6;i++)if(a[i]>>16&1)return true;return false;}
R relabel(R const&a,P const&p){
 R b{};
 for(int i=0;i<7;i++)for(int q:atoms(a[i])){
  int r=q;
  if(q>=(cut?2:1)&&q<16){
   auto [u,v]=edges[q-(cut?2:1)];r=label(p[u],p[v]);
  }
  b[i==6?6:p[i]]|=1U<<r;
 }
 return b;
}
using Tbl=vector<pair<R,set<R>>>;
Tbl read(const string &p,const vector<P>&perms,set<R>&all){
 Tbl T;ifstream in(p);R x;int n;
 while(in>>hex>>x[0]){
  for(int i=1;i<7;i++)assert(in>>hex>>x[i]);assert(in>>dec>>n);
  set<R> O;for(auto&p:perms)O.insert(relabel(x,p));
  assert(O.size()==n);
  for(auto v:O)assert(all.insert(v).second);
  T.push_back({x,move(O)});
 }
 return T;
}
int main(int argc,char**argv){
 assert(argc==2);cut=stoi(argv[1]);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(!cut||((i<cut)!=(j<cut)))edges.push_back({i,j});
 P p{};iota(p.begin(),p.end(),0);vector<P> perms;
 do{bool same=true;for(int i=0;i<6;i++)same&=(i<cut)==(p[i]<cut);if(same)perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
 set<R> N,O;Tbl X=read("N"+to_string(cut)+".out",perms,N),Y=read("O"+to_string(cut)+".out",perms,O);
 assert(!X.empty()&&!Y.empty());
 for(auto const&r:N){assert(!closed(r)&&!open(r)&&O.contains(r));}
 for(auto const&r:O)assert(!open(r));
 for(int i=0;i<6;i++){R x{};x[6]=x[i]=1;assert(N.contains(x)&&O.contains(x));}
 int probes=0,terminal=0,four=0,maxs=0;
 for(int i=0;i<X.size();i++)for(int j=i;j<X.size();j++)for(auto const&b:X[j].second){
  R z=combine(X[i].first,b);++probes;
  if(!open(z)){assert(O.contains(z));if(!closed(z))assert(N.contains(z));}
 }
 for(int i=0;i<Y.size();i++)for(int j=i;j<Y.size();j++)for(auto const&b:Y[j].second){
  R const&a=Y[i].first;
  int s=support(a)|support(b),k=popcount(unsigned(s));if(k<4)continue;
  R z=combine(a,b);++terminal;
  if(closed(z))continue;
  maxs=max(maxs,k);
  assert(k<6);
  if(!cut&&k==4){++four;int h=support(a),q=support(b);assert(!(h&q)&&popcount(unsigned(h))==2&&popcount(unsigned(q))==2);}
 }
 assert(maxs==(cut?5:4));
 cout<<"independent cut "<<cut<<" failure closures "<<probes<<" terminal "<<terminal<<" maximum closed failure support "<<maxs<<" four-support disjoint-two-plus-two "<<four<<endl;
}
