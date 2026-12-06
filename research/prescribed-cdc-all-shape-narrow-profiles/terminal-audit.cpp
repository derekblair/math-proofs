#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using H=array<uint16_t,16>;
using P=array<int,6>;
int L[4]={0,2,1,3},R[4]={0,3,1,2};
int act2(int a,int* c){return c[a/4]*4+c[a%4];}
int palette(int z,int* f){
 int t=0;for(int k=0;k<6;k++)t|=f[z>>(2*k)&3]<<(2*k);return t;
}
int permute(int z,P const&p){
 int t=0;for(int k=0;k<6;k++)t|=(z>>(2*k)&3)<<(2*p[k]);return t;
}
int load(int i){
 int p=i>>5,v=i&31;p|=(popcount(unsigned(p))&1)<<5;v|=(1^(popcount(unsigned(v))&1))<<5;
 int x=0;for(int j=0;j<6;j++)x|=(2*(p>>j&1)+(v>>j&1))<<(2*j);
 return x;
}
int projection(int a,int i,int j){return 4*(a>>(2*i)&3)+(a>>(2*j)&3);}
struct Row{vector<int> V,vl,vr;int n;array<array<int,6>,6> key;};
vector<H> vals;
map<H,int> names;
// Layer-cake: sum the maxima by taking the cardinalities of the XOR
// support after marking inputs whose weights reach each threshold level.
int lower(H const&a,H const&b){
 array<int,33> lev{};int n=0;
 for(int i=0;i<16;i++){if(a[i])lev[n++]=a[i];if(b[i])lev[n++]=b[i];}
 sort(lev.begin(),lev.begin()+n);
 int s=0,last=0;
 for(int j=0;j<n;j++){
  int k=lev[j];if(k==last)continue;unsigned seen=0;
  for(int x=0;x<16;x++)if(a[x])for(int y=0;y<16;y++)if(b[y]&&(a[x]>=k||b[y]>=k)){
   seen|=1U<<(act2(x,L)^act2(y,R));seen|=1U<<(act2(x,R)^act2(y,L));
  }
  s+=(k-last)*popcount(seen);if(s>256)return s;last=k;
 }
 return s;
}
int direct(Row const&a,Row const&b,P const&p){
 array<bool,4096> seen{};int cnt=0;vector<int> x,y;
 for(int z:b.vl)x.push_back(permute(z,p));
 for(int z:b.vr)y.push_back(permute(z,p));
 for(int i=0;i<x.size();i++)for(int j=0;j<a.V.size();j++){
  int u=a.vl[j]^y[i],v=a.vr[j]^x[i];
  if(!seen[u])seen[u]=true,++cnt;
  if(!seen[v])seen[v]=true,++cnt;
  if(cnt>256)return cnt;
 }
 return cnt;
}
bool admissible(int a,int b){
 for(int h:{1,2,4,8,16}){
  int rank=9-countr_zero(unsigned(h));
  if((max(rank+1,(a+h-1)/h)+max(rank+1,(b+h-1)/h)-1)*h<=256)return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==2);vector<Row> v;ifstream in(argv[1]);U w;
 while(in>>hex>>w){
  Row z{};for(int i=0;i<16;i++){
   if(i)assert(in>>hex>>w);
   for(;w;w&=w-1)z.V.push_back(load(64*i+countr_zero(w)));
  }
  int d;assert(in>>dec>>z.n>>d);assert(z.V.size()==z.n);
  for(int a:z.V){z.vl.push_back(palette(a,L));z.vr.push_back(palette(a,R));}
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
   H h{};for(int a:z.V)h[projection(a,i,j)]++;
   auto [it,inserted]=names.try_emplace(h,vals.size());
   if(inserted)vals.push_back(h);z.key[i][j]=it->second;
  }
  v.push_back(move(z));
 }
 assert(v.size()==1762);
 U pairs=0,perms=0,allowed=0,nomatch=0,checks=0;
 for(int ai=0;ai<v.size();ai++){
  auto const&a=v[ai];unordered_map<U,bool> cache;
  for(int bi=ai;bi<v.size();bi++){
   auto const&b=v[bi];if(!admissible(a.n,b.n))continue;++pairs;
   auto ok=[&](int i,int j,int x,int y){
    int u=a.key[i][j],w=b.key[x][y];U key=(U(u)<<32)|w;
    auto [it,k]=cache.try_emplace(key,false);
    if(k){++checks;it->second=lower(vals[u],vals[w])<=256;}
    return it->second;
   };
   bool dead=false;
   for(int i=0;i<6&&!dead;i++)for(int j=0;j<i&&!dead;j++){
    bool found=false;for(int x=0;x<6&&!found;x++)for(int y=0;y<6&&!found;y++)if(x!=y)found=ok(i,j,x,y);
    if(!found)dead=true;
   }
   if(dead){++nomatch;continue;}
   P p{};iota(p.begin(),p.end(),0);
   do{
    ++perms;bool okAll=true;for(int i=0;i<6&&okAll;i++)for(int j=0;j<i&&okAll;j++)if(!ok(p[i],p[j],i,j))okAll=false;
    if(!okAll)continue;
    ++allowed;assert(direct(a,b,p)>256);
   }while(next_permutation(p.begin(),p.end()));
  }
 }
 assert(pairs==91314&&allowed==712800);
 cout<<"Independent full/full literal terminal audit: "<<pairs<<" width-compatible orbits, "<<nomatch<<" coordinate-pair dead, "<<perms<<" relative placements, "<<checks<<" independent bound evaluations, "<<allowed<<" direct literal joins all >256\n";
}
