#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using Pair=pair<int,int>;
vector<Pair> peers;
int pe(int a,int b){if(a>b)swap(a,b);return 1<<(find(peers.begin(),peers.end(),Pair{a,b})-peers.begin());}
int mode[7];
Pair seg[7]={{0,5},{1,5},{2,6},{3,7},{4,7},{5,6},{6,7}};
bool allow(int a,int b,int m){return m==2||(m==0?a==b:a!=b);}
int rel(){
 int Z=0;
 array<int,3>a={1,2,3},b=a,c=a;
 for(auto [i,j]:peers){
  int port[5]={1,1,1,1,1};port[i]=2;port[j]=3;
  bool go=false;
  do {
   if(!allow(port[0],a[0],mode[0])||!allow(port[1],a[1],mode[1]))continue;
   do {
    if(!allow(port[2],b[0],mode[2])||!allow(a[2],b[1],mode[5]))continue;
    do {
     if(allow(port[3],c[0],mode[3])&&allow(port[4],c[1],mode[4])&&allow(b[2],c[2],mode[6]))go=true;
    }while(next_permutation(c.begin(),c.end()));
   }while(next_permutation(b.begin(),b.end()));
  }while(next_permutation(a.begin(),a.end()));
  if(go)Z|=pe(i,j);
 }
 return Z;
}
int connectivity(){
 constexpr int M=0,U=1;
 int cap[30][30]={};
 int n=5;
 auto put=[&](int a,int b){cap[a][b]++;cap[b][a]++;};
 for(int i=0;i<7;i++){
  auto [a,b]=seg[i];a=a<5?U:a-3;b=b<5?U:b-3;
  for(int j=0;j<mode[i];j++){put(a,n);put(n,M);a=n;n++;}
  put(a,b);
 }
 for(int k=0;k<5;k++){
  int path[30];fill(path,path+30,-1);path[M]=M; vector<int> Q={M};
  for(int z=0;z<(int)Q.size()&&path[U]<0;z++)for(int b=0;b<n;b++)if(path[b]<0&&cap[Q[z]][b]){path[b]=Q[z];Q.push_back(b);}
  if(path[U]<0)return k;
  for(int a=U;a!=M;a=path[a]){cap[path[a]][a]--;cap[a][path[a]]++;}
 }
 return 5;
}
int main(){
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)peers.emplace_back(i,j);
 set<int>P,B,C4; array<int,5> q={0,1,2,3,4};
 do{
  int a=0,b=0;
  for(int i=0;i<5;i++)a|=pe(q[i],q[(i+1)%5]);
  for(auto [i,j]:vector<Pair>{{0,1},{0,2},{1,2},{0,3},{0,4},{3,4}})b|=pe(q[i],q[j]);
  P.insert(a);B.insert(b);
  C4.insert(pe(q[0],q[1])|pe(q[1],q[2])|pe(q[2],q[3])|pe(q[3],q[0]));
 }while(next_permutation(q.begin(),q.end()));
 int hist[6][4]={};int goodC4=0;int profile[6][11]={};
 for(int z=0;z<2187;z++){
  for(int y=z,i=0;i<7;i++,y/=3)mode[i]=y%3;
  int c=connectivity(),r=rel();
  bool x=false,y=false;
  if(c>=4){
   bool four=false;
   for(int q:C4)four|=((r&q)==q);
   if(!four)return 1;
   ++goodC4;
  }
  for(auto p:P)x|=!(r&~p);
  for(auto b:B)y|=!(r&~b);
  hist[c][0]++;hist[c][1]+=x;hist[c][2]+=y;hist[c][3]+=x&&y;
  profile[c][popcount(unsigned(r))]++;
 }
 printf("robust modes with a C4 in their relation: %d\n",goodC4);
 for(int i=0;i<=5;i++){
  printf("cut=%d all=%d C5-contained=%d bowtie-contained=%d both=%d profile=",i,hist[i][0],hist[i][1],hist[i][2],hist[i][3]);
  for(int j=0;j<11;j++)if(profile[i][j])printf(" %d:%d",j,profile[i][j]);puts("");
 }
}
