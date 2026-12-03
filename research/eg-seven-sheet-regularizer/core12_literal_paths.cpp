#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
#ifndef EG_LAST_GAIN
#define EG_LAST_GAIN 3
#endif
constexpr int S=7,V=238,N=34,K=15, B=(V+63)/64;
const int lens[6]={1,1,2,2,1,29}, gain[6]={0,0,0,1,1,EG_LAST_GAIN};
struct E{int v,id;};
vector<E>A[V];
void add(int a,int b,int g,int j){
 for(int i=0;i<S;i++){
  int u=S*a+i,v=S*b+(i+g)%S;
  assert(u!=v && all_of(A[u].begin(),A[u].end(),[&](E e){return e.v!=v;}));
  A[u].push_back({v,j});A[v].push_back({u,j});
 }
}
using Mask=array<uint64_t,B>;
struct Path{Mask mask;uint16_t ids;array<uint8_t,16> path;};
Mask cur;
array<uint8_t,16> walk;
array<vector<Path>,V> bucket;
set<int> supports;
int r,half,limit;
bool seen(int v){return (cur[v/64]>>(v%64))&1;}
void xbit(int v){cur[v/64]^=uint64_t(1)<<(v%64);}
int singleMask(int id){return id<0?0:1<<id;}
bool rec(int v,int len,int ids){
 if(len==half){
  Mask endpoints{};endpoints[r/64]|=uint64_t(1)<<(r%64);endpoints[v/64]|=uint64_t(1)<<(v%64);
  for(const auto &p:bucket[v]){
   if(p.path[0]==walk[0])continue;
   int joint=ids|p.ids;
   if(supports.count(joint))continue;
   bool ok=true;
   for(int b=0;b<B;b++)if((p.mask[b]&cur[b])!=endpoints[b]){ok=false;break;}
   if(!ok)continue;
   supports.insert(joint);
   cout<<"support "<<joint<<" cycle "<<r;
   for(int i=0;i<half;i++)cout<<" "<<int(walk[i]);
   for(int i=half-2;i>=0;i--)cout<<" "<<int(p.path[i]);
   cout<<"\n";
   if(int(supports.size())>=limit)return true;
  }
  bucket[v].push_back({cur,static_cast<uint16_t>(ids),walk});
  return false;
 }
 for(auto e:A[v])if(e.v/S>=r/S&&!seen(e.v)){
  walk[len]=e.v;xbit(e.v);
  bool stopped=rec(e.v,len+1,ids|singleMask(e.id));
  xbit(e.v);
  if(stopped)return true;
 }
 return false;
}
int main(int argc,char**argv){
 int k=argc>1?atoi(argv[1]):32;limit=argc>2?atoi(argv[2]):4096;
 assert(4<=k&&k<=32&&k%2==0&&limit>0);
 half=k/2;
 int next=4,j=0;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
  int u=a;
  for(int i=1;i<lens[j];i++){add(u,next,0,-1);u=next++;}
  add(u,b,gain[j],-1);
 }
 assert(next==N);
 array<bool,N> paired{};
 for(int id=0;id<K;id++){
  int a,b,g;if(!(cin>>a>>b>>g)) break;
  assert(cin.good()&&4<=a&&a<N&&4<=b&&b<N&&a!=b&&(0<=g&&g<S)&&!paired[a]&&!paired[b]);
  paired[a]=paired[b]=true;add(a,b,g,id);
 }
 for(const auto &v:A)assert(v.size()==3 || v.size()==2);
 for(r=0;r<V;r+=S){
  for(auto &v:bucket)v.clear();
  cur.fill(0);xbit(r);
  if(rec(r,0,0)){cout<<"LIMIT "<<supports.size()<<"\n";return 0;}
 }
 cout<<"EXHAUSTED "<<supports.size()<<"\n";
}
