#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=238,S=7,Q=34,W=4;
constexpr int L[6]={1,1,2,2,1,29};
#ifndef EG_LAST_GAIN
#define EG_LAST_GAIN 3
#endif
const int Z[6]={0,0,0,1,1,EG_LAST_GAIN};
vector<int>A[N];
using Bits=array<uint64_t,W>;
struct Path{int u,v;Bits used;};
array<vector<Path>,31> classified;
Bits current{};
int root;
bool legal(int v){return v/S>=4;}
bool seen(int v){return (current[v/64]>>(v%64))&1;}
void bit(int v){current[v/64]^=uint64_t(1)<<(v%64);}
void make(int a,int b,int g){
 for(int i=0;i<S;i++){
  int u=S*a+i,v=S*b+(i+g)%S;
  A[u].push_back(v);A[v].push_back(u);
 }
}
void dfs(int v,int distance){
 if(distance>=1&&v>root&&legal(v))
  classified[distance].push_back({root,v,current});
 if(distance==30)return;
 for(int u:A[v])if(!seen(u)){
  bit(u);dfs(u,distance+1);bit(u);
 }
}
bool disjoint(const Bits&a,const Bits&b){
 for(int i=0;i<W;i++)if(a[i]&b[i])return false;
 return true;
}
int main() {
 int next=4,j=0;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
  int u=a;
  for(int k=1;k<L[j];k++){make(u,next,0);u=next++;}
  make(u,b,Z[j]);
 }
 assert(next==Q);
 for(root=4*S;root<N;root++){
  bit(root);dfs(root,0);bit(root);
 }
 array<array<int,N>,N> index{};
 for(auto &r:index)r.fill(-1);
 bool forbidden[N][N]{};
 for(int l:{1,3,7,15})for(auto p:classified[l])forbidden[p.u][p.v]=true;
 // Length-31 is not needed for two-edge constraints, but is needed for unary.
 for(root=4*S;root<N;root++){
  bit(root);
  auto deep=[&](auto&&self,int v,int len)->void{
   if(len==31){if(legal(v)&&v>root)forbidden[root][v]=true;return;}
   for(int u:A[v])if(!seen(u)){bit(u);self(self,u,len+1);bit(u);}
  };
  deep(deep,root,0);bit(root);
 }
 vector<pair<int,int>> P;
 int oneCount=0;
 for(int u=4*S;u<N;u++)for(int v=u+1;v<N;v++)if(!forbidden[u][v]){
  index[u][v]=index[v][u]=P.size();P.push_back({u,v});oneCount++;
 }
 cout<<"allowed "<<oneCount<<" of "<<210*209/2<<"\n";
 for(int l=1;l<=30;l++)cout<<l<<":"<<classified[l].size()<<(l==30?"\n":" ");
 vector<vector<uint64_t>> badCount(P.size(),vector<uint64_t>((P.size()+63)/64,0));
 long long newBad=0;
 auto use=[&](int u,int a,int v,int b){
  int i=index[u][a],j=index[v][b];
  if(i<0||j<0)return;
  if(i>j)swap(i,j);
  auto &z=badCount[i][j/64];
  auto r=uint64_t(1)<<(j%64);
  if(!(z&r)){z|=r;newBad++;}
 };
 for(int k:{4,8,16,32})for(int p=1;p<=k-2-p;p++){
  int q=k-2-p;
  const auto &X=classified[p],&Y=classified[q];
  for(size_t i=0;i<X.size();i++)for(size_t j=(p==q?i+1:0);j<Y.size();j++){
   const auto &x=X[i],&y=Y[j];
   if(!disjoint(x.used,y.used))continue;
   use(x.u,y.u,x.v,y.v);
   use(x.u,y.v,x.v,y.u);
  }
 }
 cout<<"exact two-edge exclusions "<<newBad<<"\n";
}
