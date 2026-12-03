#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
#ifndef TARGET_GAIN
#define TARGET_GAIN 2
#endif
constexpr int S=7,V=252;
const int len[6]={2,2,2,4,4,24}, gain[6]={0,0,0,1,1,TARGET_GAIN};
struct E{int v,k;};using O=array<int,3>;
array<vector<E>,V>A;
array<bool,V>used{};
int root,goal;
void add(O e,int k,bool put){
 auto [a,b,g]=e;
 for(int i=0;i<S;i++){
  int u=a*S+i,v=b*S+(i+g)%S;
  if(put){assert(none_of(A[u].begin(),A[u].end(),[v](E t){return t.v==v;}));A[u].push_back({v,k});A[v].push_back({u,k});}
  else{assert(A[u].back().v==v&&A[u].back().k==k&&A[v].back().v==u&&A[v].back().k==k);A[u].pop_back();A[v].pop_back();}
 }
}
bool dfs(int u,int l,int tags){
 if(u==goal){
  int k=l+1;
  return k>=4&&k<=32&&!(k&(k-1))&&(tags&6)==6;
 }
 if(l>=31)return false;
 for(auto e:A[u])if(!used[e.v]){
  used[e.v]=true;bool z=dfs(e.v,l+1,tags|e.k);used[e.v]=false;
  if(z)return true;
 }
 return false;
}
int main(){
 int next=4,j=0;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
  int u=a;for(int k=1;k<len[j];k++){add({u,next,0},0,true);u=next++;}
  add({u,b,gain[j]},0,true);
 }
 assert(next==36);
 int k;O t,u,v;long long n=0;
 while(cin>>k>>t[0]>>t[1]>>t[2]>>u[0]>>u[1]>>u[2]>>v[0]>>v[1]>>v[2]){
  assert(k==3);
  std::array<int,6> P={t[0],t[1],u[0],u[1],v[0],v[1]};
  sort(P.begin(),P.end());
  assert(P[0]>=4&&P[5]<36&&adjacent_find(P.begin(),P.end())==P.end());
  for(auto e:{t,u,v})assert(0<=e[2]&&e[2]<S);
  add(t,1,true);add(u,2,true);add(v,4,true);
  root=t[0]*S;goal=t[1]*S+t[2];used[root]=true;
  assert(dfs(root,0,1));used[root]=false;
  add(v,4,false);add(u,2,false);add(t,1,false);n++;
 }
 cout<<"literal triple exclusions checked "<<n<<"\n";
}
