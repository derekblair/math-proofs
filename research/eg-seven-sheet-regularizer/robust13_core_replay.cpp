#include <array>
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
inline void set(Bit& a,int i){a[i/64]|=1ULL<<(i%64);}
inline bool has(Bit const&a,int i){return a[i/64]>>(i%64)&1;}
bool solve(Bit const &a, Bit const &picked, uint64_t open, int lack){
 ++nodes;
 if(nodes>limit){stopped=true;return false;}
 int got=answer.size();
 if(got==target)return true;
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
    Bit q={},u=picked;set(u,v);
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
    answer.push_back(v);
    if(solve(q,u,rest&~(1ULL<<(pool[v][0]+pool[v][1]-k)),lack))return true;
    answer.pop_back();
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
 assert(argc==7);
 n=atoi(argv[5]);target=atoi(argv[4]);limit=stoull(argv[6]);assert(n>=4&&n<64);
 ifstream P(argv[1]),B(argv[2]),C(argv[3]);assert(P&&B&&C);
 E e,f;int k;
 while(P>>e[0]>>e[1]>>e[2]){assert(4<=e[0]&&e[0]<e[1]&&e[1]<n);id[e]=pool.size();pool.push_back(e);}
 layers=(pool.size()+63)/64;assert(layers<=W);
 forbid.assign(pool.size(),Bit{}); clauses.resize(pool.size());
 Bit A={}, picked={};
 for(int i=0;i<pool.size();i++){e=pool[i];set(A,i);set(inc[e[0]],i);set(inc[e[1]],i);}
 for(int i=0;i<pool.size();i++){e=pool[i];for(int j=0;j<layers;j++)forbid[i][j]=inc[e[0]][j]|inc[e[1]][j];}
 while(B>>e[0]>>e[1]>>e[2]>>f[0]>>f[1]>>f[2]>>k){assert(k==4||k==8||k==16||k==32);int a=id.at(e),b=id.at(f);set(forbid[a],b);set(forbid[b],a);}
 while(C>>k){
   assert(k>=3);vector<int> v;
   while(k--){C>>e[0]>>e[1]>>e[2];v.push_back(id.at(e));}
   for(int a:v)clauses[a].push_back(v);
 }
 bool yes=solve(A,picked,(1ULL<<n)-16,n-4-2*target);
 for(int a:answer){e=pool[a];cout<<e[0]<<" "<<e[1]<<" "<<e[2]<<endl;}
 cerr<<(yes?"SAT":stopped?"LIMIT":"EXHAUSTED")<<" "<<nodes<<endl;
}
