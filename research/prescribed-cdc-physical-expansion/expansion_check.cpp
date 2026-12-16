#include <algorithm>
#include <array>
#include <cassert>
#include <queue>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using namespace std;
vector<pair<int,int>>E;vector<vector<pair<int,int>>>A;
bool avoid(int i,array<int,3>C){return i!=C[0]&&i!=C[1]&&i!=C[2];}
int cyclic_components(array<int,3>C){
 vector<char>vis(A.size());int ans=0;
 for(int i=0;i<A.size();i++)if(!vis[i]){
  int v=0,e=0;vector<int>q; vis[i]=1;q.push_back(i);
  for(int j=0;j<q.size();j++){
   v++;
   for(auto [y,f]:A[q[j]])if(avoid(f,C)){
    e++;
    if(!vis[y]){vis[y]=1;q.push_back(y);}
   }
  }
  if(e>=2*v)ans++;
 }
 return ans;
}
int girth(){
 int z=A.size()+1;
 for(int i=0;i<E.size();i++){
  auto [u,v]=E[i];vector<int>D(A.size(),-1),q{u};D[u]=0;
  for(int j=0;j<q.size()&&D[v]<0;j++)
   for(auto [y,k]:A[q[j]])if(k!=i&&D[y]<0){D[y]=D[q[j]]+1;q.push_back(y);}
  if(D[v]>=0)z=min(z,D[v]+1);
 }
 return z;
}
int main(){
 int n,t,s;cin>>n>>t>>s;A.resize(n);set<pair<int,int>>simple;
 for(int i=0;i<t+s;i++){
  int u,v;cin>>u>>v;assert(0<=u&&u<n&&0<=v&&v<n&&u!=v&&simple.emplace(min(u,v),max(u,v)).second);
  E.emplace_back(u,v);A[u].emplace_back(v,i);A[v].emplace_back(u,i);
 }
 assert(t==n-1&&all_of(A.begin(),A.end(),[](auto const &q){return q.size()==3;}));
 int bad[4]={},tested[4]={};
 for(int i=-1;i<t+s;i++)for(int j=-1;j<t+s;j++)for(int k=-1;k<t+s;k++){
  if(i>j||j>k||(i>=0&&i==j)||(j>=0&&j==k))continue;
  int r=(i>=0)+(j>=0)+(k>=0);
  tested[r]++;bad[r]+=cyclic_components({i,j,k})>=2;
 }
 cout<<"order "<<n<<" tree "<<t<<" prescribed edges "<<s<<" girth "<<girth()<<endl;
 for(int i=1;i<=3;i++)cout<<"edge sets of size "<<i<<" tested "<<tested[i]<<" leave cyclic components "<<bad[i]<<endl;
}
