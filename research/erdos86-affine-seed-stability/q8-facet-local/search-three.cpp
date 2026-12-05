#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int M=448, V=128;
using Triple=array<int,3>;
int id[V][7], edge_ends[M][2];
vector<Triple> inc[M];
vector<array<int,4>> sq;
int jsrc, dir, side, nA, nB, target, rmax, lowcase, highcase;
long long raw[4]{}, pruned[4]{}, nodes[4]{}, ties[4]{}, saved[4]{}, hist[4][450]{};
set<vector<pair<int,int>>> seen;
array<bool,M> A,B;
vector<int> alist;

void init(){
 int p=0;
 for(int x=0;x<V;x++) for(int j=0;j<7;j++) if(!(x>>j&1)){
  id[x][j]=id[x^(1<<j)][j]=p; edge_ends[p][0]=x; edge_ends[p][1]=x^(1<<j); p++;
 }
 assert(p==M);
 for(int x=0;x<V;x++)for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if(!(x>>i&1)&&!(x>>j&1)){
  array<int,4> S{id[x][i],id[x][j],id[x^(1<<i)][j],id[x^(1<<j)][i]};sq.push_back(S);
  for(int u:S){ Triple T; int a=0;for(int v:S)if(u!=v)T[a++]=v; inc[u].push_back(T); }
 }
}
int parity(int x){return __builtin_parity((unsigned)x);}
int expand(int x,int s){int m=(1<<dir)-1;return (x&m)|((x&~m)<<1)|(s<<dir);}
int nmatch(array<int,V>* out=nullptr, vector<int>* cover=nullptr){
 array<int,V> mate; mate.fill(-1);
 unsigned long long vis=0; int rk[V], ctr=0;
 for(int y=0;y<V;y++) if(parity(y)) rk[y]=ctr++;
 auto go=[&](auto&& self,int x)->bool {
  for(int j=0;j<7;j++){
   int e=id[x][j], y=x^(1<<j);
   if(!A[e]||!B[e]||(vis>>rk[y]&1)) continue;
   vis|=1ull<<rk[y];
   if(mate[y]<0||self(self,mate[y])) {mate[y]=x; return true;}
  }
  return false;
 };
 int m=0; for(int x=0;x<V;x++)if(!parity(x)){vis=0; m+=go(go,x);}
 if(out)*out=mate;
 if(cover){
  bool reached[V]{}, matched[V]{}; vector<int> q;
  for(int x=0;x<V;x++)if(mate[x]>=0)matched[mate[x]]=true;
  for(int x=0;x<V;x++)if(!parity(x)&&!matched[x]){reached[x]=true;q.push_back(x);}
  for(size_t k=0;k<q.size();k++){
   int x=q[k]; if(parity(x)){assert(mate[x]>=0);if(!reached[mate[x]]){reached[mate[x]]=true;q.push_back(mate[x]);} continue;}
   for(int j=0;j<7;j++){int y=x^(1<<j),e=id[x][j];if(A[e]&&B[e]&&mate[y]!=x&&!reached[y]){reached[y]=true;q.push_back(y);}}
  }
  for(int x=0;x<V;x++) if(reached[x]!=bool(parity(x)))cover->push_back(x);
  assert((int)cover->size()==V-m);
 }
 return m;
}
void candidate(int r,int a,int b,int k,int val){
 vector<int> con; assert(val==nA-r+k+nB+V-nmatch(nullptr,&con));
 vector<pair<int,int>> S;
 bool edge[256][8]{}; 
 for(int e=0;e<M;e++)for(int z=0;z<2;z++) if(z?B[e]:A[e]){
  int u=expand(edge_ends[e][0],z^side),v=expand(edge_ends[e][1],z^side); S.emplace_back(u,v); 
  int d=__builtin_ctz(u^v); edge[u][d]=edge[v][d]=true;
 }
 for(int x:con){int u=expand(x,0),v=expand(x,1);S.emplace_back(u,v);edge[u][dir]=edge[v][dir]=true;}
 sort(S.begin(),S.end());
 assert((int)S.size()==val && adjacent_find(S.begin(),S.end())==S.end());
 int q8=0;
 for(int x=0;x<256;x++)for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(!(x>>i&1)&&!(x>>j&1)){
  q8++;
  assert(!(edge[x][i]&&edge[x][j]&&edge[x^(1<<i)][j]&&edge[x^(1<<j)][i]));
 }
 assert(q8==1792);
 if(!seen.insert(S).second)return;
 saved[r]++;
 if(saved[r]<=128 || val>=683){
  cout<<val<<" "<<jsrc<<" "<<dir<<" "<<side<<" "<<r<<" "<<a<<" "<<b<<" "<<k;
  for(auto [x,y]:S)cout<<" "<<x<<" "<<y;
  cout<<"\n"<<flush;
 }
 if(val>=683){cerr<<"FOUND >682\n";exit(0);}
}
bool addable(int e){for(auto T:inc[e])if(A[T[0]]&&A[T[1]]&&A[T[2]])return false;return true;}


void searchcase(){
  assert(rmax==3 && target==683);
  array<int,V> oldMate; int match0=nmatch(&oldMate); assert(nA+nB+V-match0==682);
  bool oldMatchEdge[M]{};
  for(int y=0;y<V;y++)if(oldMate[y]>=0)oldMatchEdge[id[y][__builtin_ctz(y^oldMate[y])]]=true;
  vector<int> zero;
  vector<pair<uint32_t,int>> rec;
  const auto makekey=[](int a,int b,int c){array<int,3> x{a,b,c};sort(x.begin(),x.end());return uint32_t(x[0])<<18|uint32_t(x[1])<<9|x[2];};
  for(int e=0;e<M;e++)if(!A[e]){
    vector<Triple> blockers;
    for(auto T:inc[e]) if(A[T[0]]&&A[T[1]]&&A[T[2]]) blockers.push_back(T);
    if(blockers.empty()){zero.push_back(e); continue;}
    array<int,3> R{-1,-1,-1};
    vector<vector<int>> seeds;
    auto findSeeds=[&](auto&& self,int depth)->void{
      auto has=[&](auto T){return any_of(T.begin(),T.end(),[&](int x){return find(R.begin(),R.begin()+depth,x)!=R.begin()+depth;});};
      auto b=find_if(blockers.begin(),blockers.end(),[&](auto T){return !has(T);});
      if(b==blockers.end()){
        vector<int> S(R.begin(),R.begin()+depth);sort(S.begin(),S.end());
        seeds.push_back(S);return;
      }
      if(depth==3)return;
      for(int x:*b){R[depth]=x;self(self,depth+1);}
    };
    findSeeds(findSeeds,0);
    sort(seeds.begin(),seeds.end()); seeds.erase(unique(seeds.begin(),seeds.end()),seeds.end());
    // Keeping supersets of a smaller listed seed only adds duplicate records; avoid it.
    for(auto S:seeds){
      if(any_of(seeds.begin(),seeds.end(),[&](const auto& T){return T.size()<S.size()&&includes(S.begin(),S.end(),T.begin(),T.end());}))continue;
      if(S.size()==3) rec.emplace_back(makekey(S[0],S[1],S[2]),e);
      else if(S.size()==2){for(int x:alist)if(x!=S[0]&&x!=S[1])rec.emplace_back(makekey(S[0],S[1],x),e);}
      else if(S.size()==1) for(int x:alist)if(x!=S[0])for(int y:alist)if(y>x&&y!=S[0])rec.emplace_back(makekey(S[0],x,y),e);
    }
  }
  assert(zero.size()<=1);
  for(int x:zero){A[x]=true;assert(nA+1+nB+V-nmatch()<=682);A[x]=false;}
  sort(rec.begin(),rec.end());rec.erase(unique(rec.begin(),rec.end()),rec.end());
  for(size_t i=0;i<rec.size();){
    size_t end=i+1;while(end<rec.size()&&rec[i].first==rec[end].first)end++;
    uint32_t key=rec[i].first;int a=key>>18,b=(key>>9)&511,c=key&511;
    vector<int> opts=zero;
    int removed=oldMatchEdge[a]+oldMatchEdge[b]+oldMatchEdge[c];
    raw[3]++;
    if(682-3+int(zero.size()+end-i)+removed<target){pruned[3]++;i=end;continue;}
    for(;i<end;i++)opts.push_back(rec[i].second);
    hist[3][opts.size()]++;
    A[a]=A[b]=A[c]=false;
    for(int x:opts)assert(addable(x));
    auto dfs=[&](auto&& self,int i,int k)->void{
      int guard=682-3+k+int(opts.size())-i+removed;
      if(guard<target)return;
      int val=nA-3+k+nB+V-nmatch();nodes[3]++;
      if(val>=target) candidate(3,a,b,k,val);
      if(val+(int(opts.size())-i)<target)return;
      for(int u=i;u<(int)opts.size();u++)if(addable(opts[u])){
        A[opts[u]]=true;self(self,u+1,k+1);A[opts[u]]=false;
      }
    };
    dfs(dfs,0,0);
    A[a]=A[b]=A[c]=true;
  }
}
int main(int argc,char**argv){
 init();rmax=atoi(argv[1]);target=atoi(argv[2]);lowcase=argc>3?atoi(argv[3]):0;highcase=argc>4?atoi(argv[4]):10000;
 int k=0;
 while(cin>>jsrc>>dir>>side>>nA>>nB){
  A.fill(false);B.fill(false);alist.clear();
  for(int i=0,x;i<nA;i++){cin>>x;A[x]=true;alist.push_back(x);}
  for(int i=0,x;i<nB;i++){cin>>x;B[x]=true;}
  if(lowcase<=k&&k<highcase)searchcase(); k++;
 }
 cerr<<"processed slice "<<lowcase<<" "<<min(k,highcase)<<" of "<<k<<"; target "<<target<<"\n";
 for(int r=0;r<=rmax;r++){
  cerr<<"r "<<r<<" raw "<<raw[r]<<" pruned "<<pruned[r]<<" nodes "<<nodes[r]<<" ties "<<ties[r]<<" distinct "<<saved[r]<<" histogram";
  for(int x=0;x<M;x++)if(hist[r][x]) cerr<<" "<<x<<":"<<hist[r][x]; cerr<<"\n";
 }
}
