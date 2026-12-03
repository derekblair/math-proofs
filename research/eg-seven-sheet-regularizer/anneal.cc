#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
constexpr int S=7,N=34,NN=S*N, K=15;
const int lens[6]={1,1,2,2,1,29}, voltage[6]={0,0,0,1,1,3};
struct E{int v,tag;}; struct M{int a,b,g;};
struct Graph {
 array<array<E,3>,NN> A{};
 array<int,NN> deg{};
 array<M,K> Mx{};
 array<bool,NN> used{};
 array<long long,5> cnt{};
 int target,root,orbit,ban;
 void insert(int a,int b) {assert(deg[a]<3&&deg[b]<3);A[a][deg[a]++]={b,-1};A[b][deg[b]++]={a,-1};}
 bool valid(M z) {
  auto [a,b,g]=z;
  for(int j=0;j<2;j++)if(A[S*a][j].v==S*b+g)return false;
  return true;
 }
 void assign(int j,M z){
  Mx[j]=z;
  for(int s=0;s<S;s++){
   int u=S*z.a+s,v=S*z.b+(s+z.g)%S;
   A[u][2]={v,j};A[v][2]={u,j};
  }
 }
 Graph(){
  int next=4,j=0;
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
   vector<int> p{a};
   for(int t=1;t<lens[j];t++)p.push_back(next++);
   p.push_back(b);
   for(int z=0;z<lens[j];z++)for(int k=0;k<S;k++)
    insert(S*p[z]+k,S*p[z+1]+(k+(z+1==lens[j]?voltage[j]:0))%S);
  }
  assert(next==N);
 }
 void dfs(int u,int n,int occ){
  for(auto e:A[u]){
   if(e.tag>=0&&(ban>>e.tag&1))continue;
   if(e.v==target) {
    if(u!=root) {
     int q=occ+int(e.tag==orbit),len=n+2;
     if(len==4)cnt[2]+=420/q;
     if(len==8)cnt[3]+=420/q;
     if(len==16)cnt[4]+=420/q;
    }
   }else if(n<14&&!used[e.v]){
    used[e.v]=true;
    dfs(e.v,n+1,occ+int(e.tag==orbit));
    used[e.v]=false;
   }
  }
 }
 void score(int j,int b){
  orbit=j;ban=b;root=S*Mx[j].a;target=S*Mx[j].b+Mx[j].g;
  used[root]=true;dfs(root,0,1);used[root]=false;
 }
 long long value(){
  return cnt[2]*800+cnt[3]*80+cnt[4];
 }
 long long point(int i,int j){
  cnt.fill(0);score(i,0);if(i!=j)score(j,1<<i);return value();
 }
 long long all(){
  cnt.fill(0);for(int j=0;j<K;j++)score(j,(1<<j)-1);return value();
 }
};
int main(int argc,char**argv){
 int seed=argc>1?atoi(argv[1]):2,maxIt=argc>2?atoi(argv[2]):300000;
 mt19937 rng(seed);
 Graph G;
 vector<int> V;
 for(int a=4;a<N;a++)V.push_back(a);
 shuffle(V.begin(),V.end(),rng);
 for(int i=0;i<K;i++){
  M x={V[2*i],V[2*i+1],int(rng()%S)};
  while(!G.valid(x))x.g=(x.g+1)%S;
  G.assign(i,x);
 }
 long long curr=G.all(),best=curr;
 auto record=[&](int it){
  auto c=G.all();assert(c==curr);
  cout<<it<<" : "<<G.cnt[2]/420<<","<<G.cnt[3]/420<<","<<G.cnt[4]/420<<" score "<<curr/420<<": ";
  for(auto z:G.Mx)cout<<z.a<<","<<z.b<<","<<z.g<<";";
  cout<<endl;
 };
 record(0);
 for(int it=1;it<=maxIt;it++){
  int i=rng()%K,j=rng()%K;
  auto a=G.Mx[i],b=G.Mx[j],x=a,y=b;
  if(i==j)x.g=(x.g+1+rng()%(S-1))%S;
  else {
   if(rng()%2)swap(x.a,x.b);
   if(rng()%2)swap(y.a,y.b);
   swap(x.b,y.b);
   x.g=rng()%S;y.g=rng()%S;
  }
  if(!G.valid(x)||(i!=j&&!G.valid(y)))continue;
  long long pre=G.point(i,j);
  G.assign(i,x);if(i!=j)G.assign(j,y);
  long long d=G.point(i,j)-pre;
  double T=420*(2.7*(1.0-(it%30000)/30000.0)+.18);
  if(d<=0||double(rng())/4294967296.<exp(-d/T)){
   curr+=d;
   if(curr<best){best=curr;record(it);}
   if(!curr)break;
  }else{G.assign(i,a);if(i!=j)G.assign(j,b);}
 }
}
