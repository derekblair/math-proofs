#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;
int lens[6]={1,1,2,2,1,29}, gain[6]={0,0,0,1,1,3};
int matchings[15][3]={
 {32,5,2},{16,14,0},{31,15,5},{26,8,1},{28,24,0},
 {7,12,0},{4,33,4},{27,29,0},{23,21,0},{18,20,0},
 {25,11,1},{9,19,5},{30,13,5},{22,17,0},{6,10,0}};
constexpr int PS=7,V=238;
vector<int>A[V];
void add(int a,int b,int g){
 for(int i=0;i<PS;i++){
  int u=PS*a+i,v=PS*b+(i+g)%PS;
  assert(u!=v && find(A[u].begin(),A[u].end(),v)==A[u].end());
  A[u].push_back(v);A[v].push_back(u);
 }
}
bool used[V];
long long counts[17];
void go(int u,int r,int depth,int prior){
 for(int v:A[u]){
  if(v==r&&depth>=3){if(depth==4||depth==8||depth==16)counts[depth]++;}
  else if(v>r&&depth<16&&!used[v]&&v!=prior){
    used[v]=true;
    go(v,r,depth+1,u);
    used[v]=false;
  }
 }
}
vector<int>path;
bool hit(int u,int r){
 for(int v:A[u]){
  if(v==r&&path.size()==32)return true;
  if(v<=r||used[v]||path.size()>=32)continue;
  path.push_back(v);used[v]=true;
  if(hit(v,r))return true;
  used[v]=false;path.pop_back();
 }
 return false;
}
int main(){
 int next=4,k=0;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,k++){
  int u=a;
  for(int i=1;i<lens[k];i++){add(u,next,0);u=next++;}
  add(u,b,gain[k]);
 }
 assert(next==34);
 for(auto z:matchings)add(z[0],z[1],z[2]);
 for(auto &out:A)assert(out.size()==3);
 used[0]=true;vector<int>dfs{0};int n=0;
 while(dfs.size()){int u=dfs.back();dfs.pop_back();n++;
  for(int v:A[u]) if(!used[v]){used[v]=true;dfs.push_back(v);}
 }
 assert(n==V);
 fill(begin(used),end(used),false);
 for(int u=0;u<V;u++)go(u,u,1,-1);
 assert(counts[4]==0&&counts[8]==0&&counts[16]==0);
 cout<<"238 connected cubic vertices; no C4, C8 or C16\n";
 for(int u=0;u<V;u++){
  path={u};used[u]=true;
  if(hit(u,u)){
   cout<<"C32:";
   for(int v:path)cout<<" "<<v;
   cout<<"\n";
   return 0;
  }
  used[u]=false;
 }
 assert(false);
}
