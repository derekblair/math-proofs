#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 int n,m,k;cin>>n>>m>>k;
 vector<vector<pair<int,int>>> g(n);
 for(int e=0;e<m+k;++e){int u,v;cin>>u>>v;g[u].push_back({v,e});g[v].push_back({u,e});}
 vector<int> seen(n),queue(n);
 array<int,4> stats{};unsigned counter=0;
 for(int i=0;i<n+k;++i)for(int j=i;j<n+k;++j){
  // Option i=j also checks the single-fault cases.
  int v1=i<n?i:-1,v2=j<n?j:-1,e1=i>=n?m+i-n:-1,e2=j>=n?m+j-n:-1;
  ++counter;
  if(v1>=0)seen[v1]=counter;
  if(v2>=0)seen[v2]=counter;
  int large=0, single=0;
  for(int s=0;s<n;++s)if(seen[s]!=counter){
   int head=0,tail=1; queue[0]=s;seen[s]=counter;
   while(head<tail){int v=queue[head++];
    for(auto [w,e]:g[v])if(e!=e1&&e!=e2&&seen[w]!=counter){
        seen[w]=counter;queue[tail++]=w;
    }
   }
   if(tail>1){++large;if(large>1){cerr<<"bad "<<i<<" "<<j<<"\n";return 1;}}
   else {
     if(s<8||s>10||v1<0||v2<0||v1==v2){cerr<<"bad singleton "<<i<<" "<<j<<" "<<s<<"\n";return 1;} 
     ++single;
   }
  }
  if(single>1 || large!=1){cerr<<"bad fragments";return 1;}
  if(single)++stats[0];
 }
 cout<<"all "<<counter<<" one/two vertex/leg faults pass; only "<<stats[0]<<" allowed isolated-root 2-cuts\n";
}
