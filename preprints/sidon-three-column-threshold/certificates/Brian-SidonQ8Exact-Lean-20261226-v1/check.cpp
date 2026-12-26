#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <numeric>
#include <cmath>
using B=unsigned __int128;
B bit(int v){return B(1)<<v;}
int low(B b){uint64_t l=(uint64_t)b;return l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(b>>64));}
int pc(B b){return __builtin_popcountll((uint64_t)b)+__builtin_popcountll((uint64_t)(b>>64));}
struct Solver {
 int q,D,n,target;std::array<B,128>adj{};std::vector<int>witness,path,order;
 unsigned long long nodes=0;std::array<int,128> labels{};
 Solver(int q,int D,int target,const std::vector<int>&F):q(q),D(D),n(D+1),target(target){
  order.resize(n);std::iota(order.begin(),order.end(),0);
  auto deg=[&](int v){int d=0;for(int f:F)d+=(v>=f)+(v+f<=D);return D-d;};
  std::stable_sort(order.begin()+1,order.end(),[&](int a,int b){return deg(a)>deg(b);});
  for(int i=0;i<n;i++){labels[i]=order[i];for(int j=0;j<n;j++)if(i!=j&&!std::binary_search(F.begin(),F.end(),std::abs(order[i]-order[j])))adj[i]|=bit(j);}
 }
 bool expand(B p,int size){
  nodes++;
  if(size>=target){witness=path;return true;}
  if(size+pc(p)<target)return false;
  int v[128],c[128],count=0,col=0;B remaining=p;
  while(remaining){col++;B r=remaining;while(r){int w=low(r);B b=bit(w);v[count]=w;c[count++]=col;remaining&=~b;r&=~(b|adj[w]);}}
  for(int j=count-1;j>=0;j--){
   if(size+c[j]<target)return false;
   int w=v[j];path.push_back(labels[w]);
   if(expand(p&adj[w],size+1))return true;
   path.pop_back();p&=~bit(w);
  }
  return false;
 }
 bool run(){path={0};return expand(adj[0],1);}
};
bool decision(int q,int D,int target){
 int k=D/q;assert(D<127&&k<21);std::set<std::vector<int>>seen;unsigned long long total=0;int tested=0;
 for(int sel=0;sel<(1<<k);sel++){
  std::vector<int>f;for(int d=1;d<=k;d++)f.push_back((sel>>(d-1)&1)?q*d:d);std::sort(f.begin(),f.end());f.erase(std::unique(f.begin(),f.end()),f.end());if(!seen.insert(f).second)continue;
  Solver s(q,D,target,f);bool yes=s.run();total+=s.nodes;tested++;
  if(yes){
   auto w=s.witness;std::sort(w.begin(),w.end());assert((int)w.size()==target);std::set<int>values;for(int a:w)for(int b:w)assert(values.insert(a+q*b).second);
   std::cout<<"YES q "<<q<<" D "<<D<<" r "<<target<<" selectors "<<tested<<" nodes "<<total<<" witness ";for(int a:w)std::cout<<a<<",";std::cout<<"\n"<<std::flush;return true;
  }
  if(tested%32==0)std::cout<<"progress q "<<q<<" D "<<D<<" r "<<target<<" tested "<<tested<<" nodes "<<total<<"\n"<<std::flush;
 }
 std::cout<<"NO q "<<q<<" D "<<D<<" r "<<target<<" distinct_selectors "<<tested<<" nodes "<<total<<"\n"<<std::flush;return false;
}
int main(){assert(!decision(7,61,21));assert(decision(7,62,21));bool low=decision(8,78,24);if(!low)assert(decision(8,79,24));}

