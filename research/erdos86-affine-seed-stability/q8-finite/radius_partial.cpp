#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using key=__uint128_t;
struct Hash {
 size_t operator()(key k)const {
  uint64_t x=uint64_t(k)^uint64_t(k>>64)*0x9e3779b97f4a7c15ULL;
  x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
 }
};
struct Triple {array<int,3> e; int a,hit;};
struct Solver {
 int E=1024,rad;
 bool seed[1024]={},chosen[1024]={};
 vector<int> inv[1024], blockers[1024];
 vector<Triple> triple;
 int remain[1024]={}, hist[11]={};
 vector<int> additions,rset;
 unordered_set<key,Hash> seen;
 uint64_t calls=0,pruned=0,revisits=0,expanded=0,bounded=0,partial_pruned=0;
 int ids[256][8];
 Solver(const vector<pair<int,int>>& edges,int r):rad(r){
  int pos=0;
  for(int x=0;x<256;++x) for(int i=0;i<8;++i) if(!(x>>i&1)){
    ids[x][i]=ids[x^(1<<i)][i]=pos++;
  }
  assert(pos==E);
  for(auto [a,b]:edges){
   int k=__builtin_ctz(a^b);assert((a^b)==(1<<k));int u=ids[a][k];assert(!seed[u]); seed[u]=true;
  }
  assert(edges.size()==682);
  vector<array<int,3>> raw[1024];
  for(int x=0;x<256;++x) for(int i=0;i<8;++i) for(int j=i+1;j<8;++j) if(!(x>>i&1)&&!(x>>j&1)){
    array<int,4> soup{ids[x][i],ids[x][j],ids[x^(1<<i)][j],ids[x^(1<<j)][i]};
    int a=-1,k=0; array<int,3> v;
    for(int s:soup)if(seed[s]){assert(k<3);v[k++]=s;}else a=s;
    assert(k==1||k==3);
    if(k==3) raw[a].push_back(v);
  }
  for(int a=0;a<E;++a)if(!seed[a] && int(raw[a].size())<=rad){
   additions.push_back(a);remain[a]=raw[a].size();++hist[remain[a]];
   vector<int> distinct;
   for(auto er:raw[a]){
    int j=triple.size();triple.push_back({er,a,0});blockers[a].push_back(j);
    for(int e:er){inv[e].push_back(j);distinct.push_back(e);}
   }
   sort(distinct.begin(),distinct.end());assert(adjacent_find(distinct.begin(),distinct.end())==distinct.end());
  }
 }
 void change(int e,bool in){
  assert(chosen[e]!=in);chosen[e]=in;
  if(in)rset.push_back(e);else{assert(rset.back()==e);rset.pop_back();}
  for(int j:inv[e]){
    auto &b=triple[j];
    if(in){if(!b.hit++){--hist[remain[b.a]];++hist[--remain[b.a]];}}
    else if(!--b.hit){--hist[remain[b.a]];++hist[++remain[b.a]];}
  }
 }
 bool feasible_budget(int k,int gap){
   // In each possible future budget j, the selected new edges require
   // at least the sum of the smallest t unhit-blocker counts among
   // viable edges. The j selected deletions together can hit at most
   // the sum of the j largest single-edge incidence counts.
   // For each deletion, bucket its hits by the unhit count of the
   // corresponding addition; accumulate across j.
   uint8_t count[1024][11]={};
   for(int a:additions){
     int d=remain[a];if(!d||d>gap)continue;
     for(int b:blockers[a])if(!triple[b].hit){
       for(int e:triple[b].e){++count[e][d];}
     }
   }
   int acc[1024]={};
   int num=0;
   for(int j=1;j<=gap;++j){
     num+=hist[j];
     int need=k+j+1-hist[0];
     int bins[8]={};
     for(int e=0;e<E;++e){
       acc[e]+=count[e][j];assert(acc[e]<=7); ++bins[acc[e]];
     }
     if(need>num)continue;
     int demand=0,remain_need=need;
     for(int t=1;t<=j&&remain_need>0;++t){
       int a=min(remain_need,hist[t]); demand+=t*a;remain_need-=a;
     }
     int capacity=0,avail=j;
     for(int t=7;t>0&&avail>0;--t){
       int a=min(avail,bins[t]);capacity+=t*a;avail-=a;
     }
     if(demand<=capacity)return true;
   }
   return false;
 }
 bool dfs(){
   ++calls;int k=rset.size(),gap=rad-k;
   if(hist[0]>k){
    cout<<"RELAXED WITNESS removal indexes";for(int e:rset)cout<<' '<<e;
    cout<<" enabled";for(int a:additions)if(!remain[a])cout<<' '<<a;cout<<endl;return true;
   }
   int ok=hist[0];for(int j=1;j<=gap;++j)ok+=hist[j];
   if(ok<=k+1||ok==hist[0]){++pruned;return false;}
   auto ss=rset;sort(ss.begin(),ss.end());key hash=0;
   for(int e:ss)hash=(hash<<10)|e;
   // An already present removal set has the same size except possibly
   // for a leading zero. Mark edge-count explicitly for collision-free encoding.
   hash=(hash<<4)|k;
   if(!seen.insert(hash).second){++revisits;return false;}
   if(!feasible_budget(k,gap)){++bounded;return false;}
   ++expanded;
   for(int a:additions)if(remain[a]>0&&remain[a]<=gap){
    array<int,7> todo;int t=0;
    for(int j:blockers[a])if(!triple[j].hit)todo[t++]=j;
    assert(t==remain[a]);if(activate(todo,t,0))return true;
   }
   return false;
 }
 bool activate(const array<int,7>& todo,int t,int i){
   if(i==t)return dfs();
   if(i){
     int k=rset.size(),gap=rad-k,ok=hist[0];
     if(ok>k)return dfs();
     for(int j=1;j<=gap;++j)ok+=hist[j];
     if(ok<=k+1||ok==hist[0]){++partial_pruned;return false;}
   }
   for(int e:triple[todo[i]].e){
    change(e,true);bool found=activate(todo,t,i+1);change(e,false);
    if(found)return true;
   }
   return false;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int rad=stoi(argv[1]);if(rad<0||rad>10)return 2;
 int n;cin>>n;
 for(int s=0;s<n;++s){
  int m;cin>>m;vector<pair<int,int>> es(m);for(auto &[x,y]:es)cin>>x>>y;
  Solver z(es,rad);
  bool found=z.dfs();cout<<"source "<<s<<" radius "<<rad<<" calls "<<z.calls<<" pruned "<<z.pruned
   <<" partial pruned "<<z.partial_pruned<<" incidence pruned "<<z.bounded<<" revisits "<<z.revisits<<" expanded "<<z.expanded<<" relaxed result "<<found<<endl;
 }
}
