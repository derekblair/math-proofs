#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <vector>
using namespace std;
constexpr int W=19,M=64*W,N=34,K=15;
using Bits=array<uint64_t,W>;
using O=array<int,3>;
vector<O> orbit;
map<O,int> indexOf;
vector<Bits> clash;
array<Bits,N> at{};
vector<vector<vector<int>>> mentions;
vector<int> result;
uint64_t nodes,limit;
uint32_t all=(uint32_t(1)<<30)-1;
long long repeatCap;
bool stopped=false;
uint32_t bit(int v){return uint32_t(1)<<(v-4);}
void setbit(Bits &a,int i){a[i/64]|=uint64_t(1)<<(i%64);}
bool has(const Bits&a,int i){return (a[i/64]>>(i%64))&1;}
int pickSlot(const Bits &a,uint32_t used){
 int idx=-1,best=M+1;
 for(int i=4;i<N;i++)if(!(used&bit(i))){
  int n=0;
  for(int j=0;j<W;j++)n+=popcount(a[j]&at[i][j]);
  if(!n)return -1;
  if(n<best){best=n;idx=i;}
 }
 return idx;
}
bool solve(Bits avail,Bits picked,uint32_t covered){
 if(++nodes>limit){stopped=true;return false;}
 if(covered==all)return true;
 int i=pickSlot(avail,covered);
 if(i<0)return false;
 for(int j=0;j<W;j++){
  uint64_t b=avail[j]&at[i][j];
  while(b){
   const int c=64*j+countr_zero(b);b&=b-1;
   Bits u,v=picked;setbit(v,c);
   for(int r=0;r<W;r++)u[r]=avail[r]&~clash[c][r];
   bool ok=true;
   for(auto &ng:mentions[c]){
    int missing=0,last=-1;
    for(int z:ng)if(!has(v,z)){
     if(!has(u,z)){missing=2;break;}
     last=z;
     if(++missing>=2)break;
    }
    if(!missing){ok=false;break;}
    if(missing==1){assert(last>=0);u[last/64]&=~(uint64_t(1)<<(last%64));}
   }
   if(!ok)continue;
   result.push_back(c);
   const auto &t=orbit[c];
   if(solve(u,v,covered|bit(t[0])|bit(t[1])))return true;
   result.pop_back();
   if(stopped)return false;
  }
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc>=3);
 ifstream pool(argv[1]),binary(argv[2]);
 assert(pool.good()&&binary.good());
 O x{},y{};
 while(pool>>x[0]>>x[1]>>x[2]){
  indexOf[x]=orbit.size();orbit.push_back(x);
 }
 assert(orbit.size()<=M);
 clash.resize(orbit.size());
 mentions.resize(orbit.size());
 Bits avail{},picked{};
 for(int i=0;i<int(orbit.size());i++){
  setbit(avail,i);setbit(at[orbit[i][0]],i);setbit(at[orbit[i][1]],i);
 }
 for(int i=0;i<int(orbit.size());i++)for(int j=0;j<W;j++)
  clash[i][j]=at[orbit[i][0]][j]|at[orbit[i][1]][j];
 int size;
 while(binary>>x[0]>>x[1]>>x[2]>>y[0]>>y[1]>>y[2]>>size){
  int a=indexOf.at(x),b=indexOf.at(y);
  setbit(clash[a],b);setbit(clash[b],a);
 }
 if(argc>=4){
  ifstream in(argv[3]);
  while(in>>size){
   vector<int>C(size);
   for(int i=0;i<size;i++){in>>x[0]>>x[1]>>x[2]; C[i]=indexOf.at(x);}
   if(size==1){int c=C.front();avail[c/64]&=~(uint64_t(1)<<(c%64));}
   else if(size==2){setbit(clash[C[0]],C[1]);setbit(clash[C[1]],C[0]);}
   else for(int c:C)mentions[c].push_back(C);
  }
 }
 limit=argc>=5?strtoull(argv[4],nullptr,10):100000000;
 if(solve(avail,picked,0)){
  assert(result.size()==K);
  for(int c:result){auto t=orbit[c];cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";}
  cerr<<"SAT "<<nodes<<"\n";
 }else cerr<<(stopped?"LIMIT ":"EXHAUSTED ")<<nodes<<"\n";
}
