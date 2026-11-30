#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using M=array<unsigned,3>;using TEdge=pair<int,int>;
vector<vector<TEdge>> allTrees(int m){
 vector<vector<TEdge>> T{{{0,m},{1,m},{2,m}}};
 for(int u=3;u<m;u++){
  vector<vector<TEdge>> N;int mid=m+u-2;
  for(auto x:T)for(int j=0;j<x.size();j++){
   auto [a,b]=x[j];auto y=x;y[j]={a,mid};y.push_back({b,mid});y.push_back({u,mid});N.push_back(move(y));
  }
  T=move(N);
 }
 return T;
}
array<int,8> pow3={1,3,9,27,81,243,729,2187};
unsigned maxProb(vector<array<int,7>> const&bad,int m){
 constexpr unsigned D=1<<16;
 vector<vector<unsigned>> counts(pow3[m],vector<unsigned>(1<<m));
 for(int q=0;q<pow3[m];q++){
   int x=q;array<int,7>P{};
   for(int i=0;i<m;i++)P[i]=x%3,x/=3;
   for(auto A:bad){
    int j=0;
    for(int i=0;i<m;i++)j|=int(P[i]!=A[i])<<i;
    counts[q][j]++;
   }
 }
 unsigned maxP=0;
 for(auto E:allTrees(m)){
  vector<vector<unsigned>> n(1<<(m-3),vector<unsigned>(1<<m));
  vector<int> l(m),deg(m-2);
  vector<pair<int,int>> internal;
  for(auto [a,b]:E){
   if(a<m)swap(a,b);assert(a>=m);
   int A=3*(a-m)+deg[a-m]++;
   if(b<m)l[b]=A;
   else internal.emplace_back(A,3*(b-m)+deg[b-m]++);
  }
  array<int,15>s{};
  auto visit=[&](auto self,int d)->void{
   if(d==m-2){
    int a=0,b=0, i=0;
    for(int j=0;j<m;j++)a+=s[l[j]]*pow3[j];
    for(auto[x,y]:internal)b|=int(s[x]!=s[y])<<i++;
    for(int j=0;j<(1<<m);j++)n[b][j]+=counts[a][j];
    return;
   }
   array<int,3>P{0,1,2};
   do {for(int j=0;j<3;j++)s[3*d+j]=P[j];self(self,d+1);}while(d>0&&next_permutation(P.begin(),P.end()));
  };
  visit(visit,0);
  for(int i=0;i<n.size();i++)for(int j=0;j<n[i].size();j++){
   int ex=m-3+popcount(unsigned(i))+popcount(unsigned(j));
   maxP=max(maxP,n[i][j]*(D>>ex));
  }
 }
 return maxP;
}
int main(){
 vector<pair<int,int>> E;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)E.emplace_back(a,b);
 array<int,10>P{1,3,9,27,81,243,729,2187,6561,19683};
 vector<bool> full(59049);
 for(int v=0;v<59049;v++){
  int w=v,n=0;array<int,8> row{};
  for(auto[a,b]:E){
   int c=w%3+1;w/=3;int q=((c<<(2*a))^(c<<(2*b)))&255;
   while(q){int i=bit_width(unsigned(q))-1;
    if(row[i])q^=row[i];else{row[i]=q;n++;break;}}
  }
  full[v]=(n==8);
 }
 array<int,6> G{};
 while(cin>>G[0]>>G[1]>>G[2]>>G[3]>>G[4]>>G[5]){
  vector<int> tags;for(int i=0;i<10;i++)if(find(G.begin(),G.end(),i)==G.end())tags.push_back(i);
  int keep=(G==array<int,6>{0,7,1,6,5,8})?3:0;
  {
  int m=4+popcount(unsigned(keep));
  vector<array<int,7>> bad;
  string bits;
  for(int p=0;p<pow3[m];p++){
   int q=p,v=0;array<int,7>A{};
   for(int t=0;t<4;t++)A[t]=q%3,q/=3,v+=A[t]*P[tags[t]];
   int K[3]={};for(int z=0,i=4;z<3;z++)if(keep>>z&1){A[i]=q%3;q/=3;K[z]=A[i++]+1;}
   bool projected=false;
   for(int a=1;a<=3;a++)if(!K[0]||K[0]==a)for(int b=1;b<=3;b++)if(!K[1]||K[1]==b)for(int c=1;c<=3;c++)if(!K[2]||K[2]==c){
    bool fail=true;
    for(int x=1;x<=3;x++)if(x!=a)
     for(int y=1;y<=3;y++)if(y!=b)
      for(int z=1;z<=3;z++)if(z!=c)
       fail&=!full[v+(x-1)*P[G[0]]+((x^a)-1)*P[G[1]]+
                     (y-1)*P[G[2]]+((y^b)-1)*P[G[3]]+
                     (z-1)*P[G[4]]+((z^c)-1)*P[G[5]]];
    projected|=fail;
   }
   bits+=projected?'1':'0';
   if(projected)bad.push_back(A);
  }
  unsigned n=maxProb(bad,m);
  for(int x:G)cout<<x<<" ";cout<<keep<<" "<<bits<<" "<<n<<"\n";
  }
 }
}
