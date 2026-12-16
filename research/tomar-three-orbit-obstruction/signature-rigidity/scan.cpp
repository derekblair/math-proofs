#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <unordered_set>
#include <map>
#include <random>
#include <algorithm>
#include <cstdint>
using namespace std;
using X=__uint128_t;
const int N=117;
int low(X a){return (uint64_t)a?__builtin_ctzll((uint64_t)a):64+__builtin_ctzll(a>>64);}
int pc(X a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll(a>>64);}
X full=((X)1<<117)-1;
using B=array<X,13>;
using Q=array<X,9>;
array<X,N> one,meet;
vector<array<uint8_t,9>> parallel;
B base;
map<string,uint64_t> counts;
uint64_t branch=0;
struct Key{
 size_t operator()(const B& b) const{
  size_t x=19;
  for(X p:b) x=(x*UINT64_C(1002979474531032179))^(size_t)p^(size_t)(p>>64);
  return x;
 }
};
bool comp(const Q&a,const Q&b){
 for(X x:a)for(X y:b){X u=x&y;if(u&(u-1))return false;}
 return true;
}
void generate(X U,const vector<X>& C,const vector<int>* idx,Q& v,int i,vector<Q>&out){
 ++branch;
 if(!U){assert(i==9);out.push_back(v);return;}
 vector<int> opts;size_t best=C.size()+1;
 for(X q=U;q;q&=q-1){
  vector<int> cand;
  for(int j:idx[low(q)])if((C[j]&U)==C[j]){cand.push_back(j);if(cand.size()==best)break;}
  if(cand.empty())return;
  if(cand.size()<best){opts=move(cand);best=opts.size();}
  if(best<=1)break;
 }
 for(int j:opts){v[i]=C[j];generate(U^C[j],C,idx,v,i+1,out);}
}
bool move_random(B&V,mt19937_64& rng){
 vector<pair<int,int>> ix;
 for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)ix.emplace_back(i,j);
 shuffle(ix.begin(),ix.end(),rng);
 for(auto [a,b]:ix){
  X rem=V[a]|V[b];
  vector<X> C;
  while(rem){
   X f=rem&(~rem+1), comp=f;
   while(f){
    int x=low(f);f&=f-1;
    X d=(meet[x]&rem)&~comp;
    comp|=d;f|=d;
   }
   C.push_back(comp);rem^=comp;
  }
  if(C.size()<2)continue;
  int s=1+rng()%((1<<(C.size()-1))-1);
  X W=0;
  for(int j=0;j<(int)C.size()-1;j++)if(s>>j&1)W|=C[j];
  V[a]^=W;V[b]^=W; assert(pc(V[a])==9 && pc(V[b])==9);
  sort(V.begin(),V.end());return true;
 }
 return false;
}
void print(X u){for(;u;u&=u-1)cout<<low(u)<<' ';cout<<"\n";}
bool check(B& V){
 int role[N];for(int k=0;k<13;k++)for(X u=V[k];u;u&=u-1)role[low(u)]=k;
 vector<X> rows[8192];vector<int> masks;
 for(const auto& y:parallel){
  int seen=0;bool ok=true;
  for(int i:y){int q=1<<role[i];if(seen&q){ok=false;break;}seen|=q;}
  if(!ok)continue;
  int mask=8191^seen;
  if(rows[mask].empty())masks.push_back(mask);
  X w=0;for(int i:y)w|=one[i];rows[mask].push_back(w);
 }
 map<int,vector<Q>> active;
 for(int m:masks){
  auto &C=rows[m];
  if(C.size()<9)continue;
  vector<int> idx[N];
  for(int i=0;i<(int)C.size();i++)for(X u=C[i];u;u&=u-1)idx[low(u)].push_back(i);
  X U=0;for(int i=0;i<13;i++)if(!((m>>i)&1))U|=V[i];
  bool ok=true;for(X u=U;u;u&=u-1)if(idx[low(u)].empty()){ok=false;break;}
  if(!ok)continue;
  Q tmp; vector<Q> out;
  generate(U,C,idx,tmp,0,out);
  if(!out.empty())active.emplace(m,move(out));
 }
 counts["active_masks_"+to_string(active.size())]++;
 if(active.size()<3)return false;
 map<pair<int,int>,vector<vector<int>>> e;
 for(auto&[m,X]:active)for(auto&[n,Y]:active)if(m<n && __builtin_popcount(m&n)==1){
  vector<vector<int>> L(X.size());
  bool any=false;
  for(int a=0;a<(int)X.size();a++)for(int b=0;b<(int)Y.size();b++)if(comp(X[a],Y[b])){L[a].push_back(b);any=true;}
  if(any)e[{m,n}]=move(L);
 }
 bool tri=false;
 for(auto&[p,E]:e) for(auto&[q,I]:e) if(p.first==q.first&&p.second<q.second&&e.count({p.second,q.second})){
  int a=p.first,b=p.second,c=q.second;
  for(int i=0;i<(int)E.size();i++)for(int j:E[i])for(int k:I[i])if(binary_search(e.at({b,c})[j].begin(),e.at({b,c})[j].end(),k)){
   tri=true;
   for(auto&[d,H]:active){
    if(d<=c || !e.count({a,d})||!e.count({b,d})||!e.count({c,d}))continue;
    for(int z:e.at({a,d})[i])if(binary_search(e.at({b,d})[j].begin(),e.at({b,d})[j].end(),z)&&binary_search(e.at({c,d})[k].begin(),e.at({c,d})[k].end(),z)){
      cout<<"FOUND ABSTRACT FOUR "<<a<<' '<<b<<' '<<c<<' '<<d<<"\n";
      for(X U:V)print(U);
      for(auto [l,u]:vector<pair<int,int>>{{a,i},{b,j},{c,k},{d,z}})for(X w:active[l][u])print(w);
      return true;
    }
   }
  }
 }
 if(tri)counts["states_with_abstract_triple"]++;
 return false;
}
int main(int argc,char**argv){
 assert(argc==4 || argc==5);
 bool skip_base=(argc==5);
 ifstream f(argv[1]);array<unsigned,N> p;
 for(int i=0;i<N;i++){one[i]=(X)1<<i;f>>p[i];}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j&&(p[i]&p[j]))meet[i]|=one[j];
 for(int k=0;k<13;k++)for(int j=0;j<9;j++){int b;f>>b;base[k]|=one[b];}
 int n;f>>n;parallel.resize(n);
 for(auto& q:parallel)for(auto& v:q){int t;f>>t;v=t;}
 assert(f);
 mt19937_64 rng(strtoull(argv[2],nullptr,10));int effort=atoi(argv[3]);
 unordered_set<B,Key> seen;B V=base;sort(V.begin(),V.end()); base=V;
 uint64_t ntest=0;
 for(int i=0;i<effort;i++){
  if(i%200==0)V=base;
  if(seen.insert(V).second && (!skip_base||V!=base)){
   ++ntest;if(check(V))return 0;
  }
  if(!move_random(V,rng)){cout<<"isolated\n";break;}
 }
 cout<<"tested distinct "<<ntest<<" effort "<<effort<<" exact cover nodes "<<branch<<endl;
 for(auto&[k,v]:counts)cout<<k<<' '<<v<<endl;
}
