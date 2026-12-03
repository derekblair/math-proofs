#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
#ifndef EG_LAST_GAIN
#define EG_LAST_GAIN 3
#endif
constexpr int S=7,V=238;
const int lens[6]={1,1,2,2,1,29},gain[6]={0,0,0,1,1,EG_LAST_GAIN};
struct A{int v,id;};
array<vector<A>,V> adj;
array<bool,V> used{};
void edges(int a,int b,int q,int id,bool put){
 for(int s=0;s<S;s++){
  int u=S*a+s,v=S*b+(s+q)%S;
  if(put){
   assert(u!=v&&none_of(adj[u].begin(),adj[u].end(),[v](A e){return v==e.v;}));
   adj[u].push_back({v,id});adj[v].push_back({u,id});
  }else {
   assert(adj[u].back().v==v&&adj[u].back().id==id);
   assert(adj[v].back().v==u&&adj[v].back().id==id);
   adj[u].pop_back();adj[v].pop_back();
  }
 }
}
int goal, wanted;
bool visit(int u,int len,bool second) {
 if(len==wanted-1)return u==goal&&second;
 if(u==goal)return false;
 for(auto e:adj[u])if(!used[e.v]){
  used[e.v]=true;
  bool found=visit(e.v,len+1,second||e.id==2);
  used[e.v]=false;
  if(found)return true;
 }
 return false;
}
int main(){
 int j=0,next=4;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
  int u=a;
  for(int x=1;x<lens[j];x++){edges(u,next,0,0,true);u=next++;}
  edges(u,b,gain[j],0,true);
 }
 assert(next==34);
 int a,b,x,c,d,y,k;
 long long count=0;
 while(cin>>a>>b>>x>>c>>d>>y>>k){
  assert(4<=a&&a<b&&b<34&&4<=c&&c<d&&d<34&&a!=c&&a!=d&&b!=c&&b!=d);
  assert(0<=x&&x<S&&0<=y&&y<S&&(k==4||k==8||k==16||k==32));
  edges(a,b,x,1,true);edges(c,d,y,2,true);
  int root=a*S;goal=b*S+x;wanted=k;
  used[root]=true;
  assert(visit(root,0,false));
  used[root]=false;
  edges(c,d,y,2,false);edges(a,b,x,1,false);
  count++;
 }
 cout<<"replayed "<<count<<" binary exclusions on actual 238-vertex lifts\n";
}
