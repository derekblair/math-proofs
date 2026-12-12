#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Z=__uint128_t;
struct Hash{size_t operator()(Z z)const{
  return hash<U>{}((U)z)^(hash<U>{}((U)(z>>64))*0x9e3779b97f4a7c15ull);
}};
constexpr Z all=((Z)1<<66)-1;
vector<Z> masks;
vector<vector<int>> N;
struct Counts{
 vector<Z> bins[66];vector<int> order;
 unordered_map<Z,U,Hash> memo;
 explicit Counts(const vector<Z>& a){
  for(int i=0;i<66;++i){order.push_back(i);for(Z m:a)if(m>>i&1)bins[i].push_back(m);}
  stable_sort(order.begin(),order.end(),[&](int i,int j){return bins[i].size()<bins[j].size();});
 }
 U count(Z left){
  if(!left)return 1;
  if(auto i=memo.find(left);i!=memo.end())return i->second;
  assert(memo.size()<500000);
  int i=0;for(int j:order)if(left>>j&1){i=j;break;}
  U s=0;for(Z m:bins[i])if((left&m)==m)s+=count(left^m);
  return memo[left]=s;
 }
};
Z key(vector<int> S){
 sort(S.begin(),S.end());Z x=0;
 assert(S.size()<=11);
 for(int i:S){assert(0<=i&&i<511);x=(x<<9)+(i+1);}
 return x;
}
unordered_set<Z,Hash> bad;
U fixedTotal=0;
struct FixedCovers{
 vector<pair<Z,vector<int>>> A;
 vector<int> by[66],ord,chosen;
 explicit FixedCovers(const vector<int>& p){
  vector<bool> seen(masks.size());
  for(int i=0;i<(int)masks.size();++i)if(!seen[i]){
    vector<int> s;Z m=0;bool ok=true;
    for(int j=i;!seen[j];j=p[j]){
       seen[j]=true;s.push_back(j);
       if(m&masks[j])ok=false;
       m|=masks[j];
    }
    if(ok)A.push_back({m,s});
  }
  for(int i=0;i<66;++i){
     ord.push_back(i);
     for(int c=0;c<(int)A.size();++c)if(A[c].first>>i&1)by[i].push_back(c);
  }
  stable_sort(ord.begin(),ord.end(),[&](int i,int j){return by[i].size()<by[j].size();});
 }
 void cover(Z left){
    if(!left){assert(++fixedTotal<=600000);bad.insert(key(chosen));return;}
    int i=0;for(int j:ord)if(left>>j&1){i=j;break;}
    for(int k:by[i]){
      auto &[m,ids]=A[k];
      if((left&m)!=m)continue;
      size_t cap=chosen.size();chosen.insert(chosen.end(),ids.begin(),ids.end());
      cover(left^m);chosen.resize(cap);
    }
 }
};
int main(){
 int n,h;cin>>n>>h;assert(cin&&n==399&&h==576);
 masks.resize(n);
 for(Z &m:masks){U l,u;cin>>u>>l;m=((Z)u<<64)|l;}
 N.assign(h,vector<int>(n));int ni=0;
 for(auto &p:N){
  bool id=true;
  for(int i=0;i<n;++i){cin>>p[i];id&=i==p[i];}
  if(id){++ni;continue;}
  FixedCovers(p).cover(all);
 }
 assert(ni==1&&fixedTotal==492480);
 Counts whole(masks);U raw=whole.count(all);
 assert(raw==7191936);
 cout<<"raw "<<raw<<" fixed incidences "<<fixedTotal<<" nonfree "<<bad.size()<<'\n';
 U free=raw-bad.size();
 // Check disjoint full 576-element orbits of every proposed free representative.
 unordered_set<Z,Hash> reps;
 int l;
 while(cin>>l){
   vector<int> S(l);Z cover=0;
   for(int &i:S){cin>>i;assert(0<=i&&i<n&&(cover&masks[i])==0);cover|=masks[i];}
   assert(cover==all);
   const Z self=key(S);
   assert(!bad.count(self));
   Z least=~(Z)0;
   int fixed=0;
   for(const auto &p:N){
      auto T=S;for(int &j:T)j=p[j];
      Z k=key(T);least=min(least,k);fixed+=k==self;
   }
   assert(fixed==1&&reps.insert(least).second);
 }
 assert(free==reps.size()*h);
 cout<<"free labeled "<<free<<" disjoint 576-orbits "<<reps.size()<<'\n';
}
