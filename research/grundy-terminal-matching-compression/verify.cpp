#include <array>
#include <cassert>
#include <iostream>
#include <random>
#include <utility>
#include <vector>
#include <algorithm>
using namespace std;
bool acyclic(const vector<int>& a,const vector<int>& col){
 int left=0;for(int i=0;i<(int)col.size();i++)if(col[i]>=0)left|=1<<i;
 while(left){int remove=0;for(int u=left;u;u&=u-1){int i=__builtin_ctz((unsigned)u),out=0;for(int v=left&~(1<<i);v;v&=v-1){int j=__builtin_ctz((unsigned)v);out|=a[i]&(1<<col[j]);}if(!out)remove|=1<<i;}if(!remove)return false;left^=remove;}return true;
}
int projected(const vector<int>& a,int x,int y){
 int n=a.size(),best=0;vector<int> col(n,-1);
 auto go=[&](auto&& self,int i,int used,int count)->void{
  if(i<n){self(self,i+1,used,count);for(int v=a[i]&~used;v;v&=v-1){int j=__builtin_ctz((unsigned)v);col[i]=j;self(self,i+1,used|(1<<j),count+1);col[i]=-1;}return;}
  if(!acyclic(a,col))return;
  for(int p=0;p<5;p++)for(int q=0;q<5;q++){
   auto adj=a, c=col;int mask=used,score=count;bool ok=true;
   for(auto [start,finish,state]:{array<int,3>{x,y,p},array<int,3>{y,x,q}}){
    // 0 none; 1 left outer; 2 right outer; 3 middle; 4 both outer.
    if(state==1||state==4){if(c[start]!=-1)ok=false;}
    if(state==2||state==4){if(mask&(1<<finish))ok=false;mask|=1<<finish;}
    if(state==3||state==4)adj[start]|=1<<finish;
    if(state==4)c[start]=finish;
    score+=state==4?2:state>0;
   }
   if(ok&&score>best&&acyclic(adj,c))best=score;
  }
 };
 go(go,0,0,0);return best;
}
int exact(const vector<int>& a){
 int n=a.size();vector<int> d(1<<n);
 for(int s=(1<<n)-1;s>=0;s--)for(int m:a)if((s|m)!=s)d[s]=max(d[s],1+d[s|m]);
 return d[0];
}
vector<int> aug(vector<int>a,int x,int y){
 int n=a.size();a.resize(n+2);
 auto edge=[&](int i,int j){a[i]|=1<<j;a[j]|=1<<i;};
 edge(x,n);edge(n,n+1);edge(n+1,y);return a;
}
bool path(const vector<int>& a,int x,int y,int k,int seen){
 if(k==0)return x==y;if(x==y)return false;
 for(int v=a[x]&~seen;v;v&=v-1){int j=__builtin_ctz((unsigned)v);if(path(a,j,y,k-1,seen|(1<<j)))return true;}return false;
}
int main(){
 long checked=0;
 auto check=[&](const vector<int>&a,int x,int y){
  auto b=aug(a,x,y);int direct=exact(b),cp=projected(a,x,y),gain=direct-exact(a);
  assert(direct==cp);assert(gain>=0&&gain<=4);checked++;return gain;
 };
 for(int n=2;n<=5;n++){vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)e.push_back({i,j});
  for(int m=0;m<1<<(int)e.size();m++){vector<int>a(n);for(int i=0;i<(int)e.size();i++)if(m&(1<<i)){auto [j,k]=e[i];a[j]|=1<<k;a[k]|=1<<j;}
   for(auto [x,y]:e)if(!(a[x]&(1<<y)))check(a,x,y);
  }
 }
 long c4n=0;mt19937 gen(621208);
 array<long,5> gainct={};
 for(int i=0;i<220;i++){int n=6+i%4;vector<int>a(n);auto e=[&](int x,int y){a[x]|=1<<y;a[y]|=1<<x;};
  for(int x=0;x<n;x++)e(x,(x+1)%n);
  for(int j=0;j<i%32;j++){int x=gen()%n,y=gen()%n;if(x!=y&&!(a[x]&(1<<y))&&!path(a,x,y,3,1<<x))e(x,y);}
  for(int x=0;x<n;x++){assert(__builtin_popcount((unsigned)a[x])>=2);for(int y=x+1;y<n;y++){
   assert(__builtin_popcount((unsigned)(a[x]&a[y]))<=1);
   if(!(a[x]&(1<<y))&&path(a,x,y,4,1<<x)){gainct[check(a,x,y)]++;c4n++;}
  }}
 }
 const vector<pair<int,int>> E={{0,1},{0,4},{0,7},{0,8},{0,11},{1,2},{2,3},{2,6},{2,9},{2,10},{3,4},{4,5},{4,11},{5,6},{6,7},{7,8},{8,9},{9,10},{10,11}};
 vector<int> h(12);for(auto [i,j]:E){h[i]|=1<<j;h[j]|=1<<i;}
 assert(check(h,1,3)==2);
 vector<int> k={2,1,8,4};assert(check(k,0,2)==2);
 cout<<"Result "<<checked<<" cases, "<<c4n<<" added six-cycle samples:";for(long x:gainct)cout<<" "<<x;cout<<"\n";
}
