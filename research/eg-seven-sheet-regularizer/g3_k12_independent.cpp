#include <algorithm>
#include <array>
#include <set>
#include <vector>
#include <map>
#include <fstream>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <bit>
using namespace std;
constexpr int NMAX=90,W=32;
using Bit=array<uint64_t,W>;
using E=array<int,3>;
vector<E> pool;map<E,int> id;vector<Bit> forbid;array<Bit,NMAX> inc{};
vector<vector<vector<int>>> clauses;
vector<int> answer; uint64_t nodes=0,limit; int n,layers,target;
bool stopped=false;
#include "g3_k12_independent_paths.hpp"
inline void setbit(Bit& a,int i){a[i/64]|=1ULL<<(i%64);}
inline bool has(Bit const&a,int i){return a[i/64]>>(i%64)&1;}
std::set<vector<E>> cutSupports;
void record(E last){
 vector<E>S;
 vector<int> in=answer;
 in.push_back(id.at(last));
 int k=checker.cycle.size();
 for(int i:in){
  auto e=pool[i];
  for(int j=0;j<k;j++){int x=checker.cycle[j],y=checker.cycle[(j+1)%k];if(x>y)swap(x,y);
   if(x/7==e[0]&&y/7==e[1]&&(x%7+e[2])%7==y%7){S.push_back(e);break;}
  }
 }
 sort(S.begin(),S.end());
 assert(S.size()>=3);
 if(!cutSupports.insert(S).second)return;
 cout<<"["<<k<<",[";bool comma=false;
 for(auto e:S){if(comma)cout<<",";comma=true;cout<<"["<<e[0]<<","<<e[1]<<","<<e[2]<<"]";}
 cout<<"],[";comma=false;
 for(int x:checker.cycle){if(comma)cout<<",";comma=true;cout<<x;}cout<<"]]\n";
}
map<vector<E>,bool> ledger;
int leaves=0;
bool leaf_open(){
 ++leaves;
 vector<E> S;for(int v:answer)S.push_back(pool[v]);
 sort(S.begin(),S.end());
 auto it=ledger.find(S);
 if(it==ledger.end())return true;
 it->second=true;
 return false;
}
bool solve(Bit const &a, Bit const &picked, uint64_t open, int lack){
 ++nodes;
 if(nodes%10000==0)cerr<<"progress "<<nodes<<" "<<checker.scans<<" "<<checker.rejects<<" depth "<<answer.size()<<endl;
 if(nodes>limit){stopped=true;return false;}
 int got=answer.size();
 if(got==target)return leaf_open();
 int k=-1,small=100000;
 uint64_t candidate=open;
 while(candidate) {
   int i=countr_zero(candidate);candidate&=candidate-1;
   int cnt=0;
   for(int j=0;j<layers;j++)cnt+=popcount(a[j]&inc[i][j]);
   if(cnt<small){small=cnt;k=i;if(!cnt)break;}
 }
 if(k<0)return false;
 uint64_t rest=open&~(1ULL<<k);
 for(int j=0;j<layers;j++){
  uint64_t b=a[j]&inc[k][j];
  while(b){
    int v=j*64+countr_zero(b);b&=b-1;
    Bit q={},u=picked;setbit(u,v);
    for(int z=0;z<layers;z++)q[z]=a[z]&~forbid[v][z];
    bool ok=true;
    for(auto const& C:clauses[v]){
      int missing=0,last=0;
      for(int x:C) if(!has(u,x)){
         if(!has(q,x)){missing=2;break;}
         last=x;if(++missing==2)break;
      }
      if(!missing){ok=false;break;}
      if(missing==1)q[last/64]&=~(1ULL<<(last%64));
    }
    if(!ok)continue;
    checker.add(pool[v]);
    if(answer.size()>=2 && checker.check(pool[v])){checker.del(pool[v]);continue;}
    answer.push_back(v);
    if(solve(q,u,rest&~(1ULL<<(pool[v][0]+pool[v][1]-k)),lack))return true;
    answer.pop_back();checker.del(pool[v]);
    if(stopped)return false;
  }
 }
 if(lack){
   Bit q={};for(int z=0;z<layers;z++)q[z]=a[z]&~inc[k][z];
   if(solve(q,picked,rest,lack-1))return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==8);
 ifstream L(argv[7]);assert(L);
 vector<E> S(12);
 while(L>>S[0][0]>>S[0][1]>>S[0][2]){
  for(int i=1;i<12;i++)L>>S[i][0]>>S[i][1]>>S[i][2];
  sort(S.begin(),S.end());assert(ledger.emplace(S,false).second);
 }
 n=atoi(argv[5]);target=atoi(argv[4]);limit=stoull(argv[6]);assert(n>=4&&n<64);
 ifstream P(argv[1]),B(argv[2]),C(argv[3]);assert(P&&B&&C);
 E e,f;int k;
 while(P>>e[0]>>e[1]>>e[2]){assert(4<=e[0]&&e[0]<e[1]&&e[1]<n);id[e]=pool.size();pool.push_back(e);}
 layers=(pool.size()+63)/64;assert(layers<=W);
 forbid.assign(pool.size(),Bit{}); clauses.resize(pool.size());
 Bit A={}, picked={};
 for(int i=0;i<pool.size();i++){e=pool[i];setbit(A,i);setbit(inc[e[0]],i);setbit(inc[e[1]],i);}
 for(int i=0;i<pool.size();i++){e=pool[i];for(int j=0;j<layers;j++)forbid[i][j]=inc[e[0]][j]|inc[e[1]][j];}
 while(B>>e[0]>>e[1]>>e[2]>>f[0]>>f[1]>>f[2]>>k){assert(k==4||k==8||k==16||k==32);int a=id.at(e),b=id.at(f);setbit(forbid[a],b);setbit(forbid[b],a);}
 while(C>>k){
   assert(k>=3);vector<int> v;
   while(k--){C>>e[0]>>e[1]>>e[2];v.push_back(id.at(e));}
   for(int a:v)clauses[a].push_back(v);
 }
 bool yes=solve(A,picked,(1ULL<<n)-16,n-4-2*target);
 for(int a:answer){e=pool[a];cout<<e[0]<<" "<<e[1]<<" "<<e[2]<<endl;}
 int seen=0;for(auto const &[S,b]:ledger)if(b)++seen;
 cerr<<"partial-core leaves "<<leaves<<" verified ledger hits "<<seen<<" of "<<ledger.size()<<endl;
 if(!yes&&!stopped)assert(seen==int(ledger.size())&&leaves==seen);
 cerr<<"literal scan counts "<<checker.scans<<" "<<checker.rejects<<" "<<cutSupports.size()<<endl;
 cerr<<(yes?"SAT":stopped?"LIMIT":"EXHAUSTED")<<" "<<nodes<<endl;
}
