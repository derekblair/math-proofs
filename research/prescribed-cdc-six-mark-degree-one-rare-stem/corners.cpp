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
  vector<unsigned> table;
  for(int i=0;i<n.size();i++)for(int j=0;j<n[i].size();j++){
   int ex=m-3+popcount(unsigned(i))+popcount(unsigned(j));
   table.push_back(n[i][j]*(D>>ex));
  }
  for (int j=0;j<table.size();j++)for(int k=0;k<2*m-3;k++)if(!(j>>k&1)){
   unsigned a=table[j],b=table[j|(1<<k)],score=max(a+3*b,2*a+2*b);
   if(score>=4*25600){cout<<"MIX "<<j<<" "<<k<<" "<<a<<" "<<b<<" "<<score/4<<" | ";for(auto [u,v]:E)cout<<u<<","<<v<<" ";cout<<"\n";}
  }
  for (int j=0;j<table.size();j++)if(table[j]>=25600){
   cout<<"HIGH "<<j<<" "<<table[j]<<" | ";for(auto [u,v]:E)cout<<u<<","<<v<<" ";cout<<"\n";
  }
  maxP=max(maxP,*max_element(table.begin(),table.end()));
 }
 return maxP;
}
int main(int argc,char**argv){
 int k=atoi(argv[1]);int base=9-2*k;assert(k==2||k==3);
 vector<pair<int,int>> E;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(a||b!=1)E.emplace_back(a,b);
 array<int,9>P{1,3,9,27,81,243,729,2187,6561};
 vector<bool> full(19683);
 for(int v=0;v<19683;v++){
  int w=v,n=0;array<int,8> row{};
  for(auto[a,b]:E){
   int c=w%3+1;w/=3;int q=((c<<(2*a))^(c<<(2*b)))&255;
   while(q){int i=bit_width(unsigned(q))-1;
    if(row[i])q^=row[i];else{row[i]=q;n++;break;}}
  }
  full[v]=(n==8);
 }
 vector<int> G(2*k);
 while(cin>>G[0]){
  for(int j=1;j<2*k;j++)cin>>G[j];
  vector<int> tags;for(int i=0;i<9;i++)if(find(G.begin(),G.end(),i)==G.end())tags.push_back(i);
  for(int K=7;K<=7;K++){
  int m=base+popcount(unsigned(K));
  vector<array<int,7>> bad;
  for(int p=0;p<pow3[m];p++){
   int q=p,v=0;array<int,7>A{};
   for(int i=0;i<base;i++)A[i]=q%3,q/=3,v+=A[i]*P[tags[i]];
   int C[3]={};for(int i=0,j=base;i<k;i++)if(K>>i&1){A[j]=q%3;q/=3;C[i]=A[j++]+1;}
   bool projected=false;
   for(int z=0;z<pow3[k];z++){
    int o=z;bool fail=true;vector<int> wh{k,k,k};
    bool aligns=true;for(int i=0;i<k;i++){wh[i]=o%3+1;o/=3;aligns&=!C[i]||C[i]==wh[i];}
    if(!aligns)continue;
    for(int B=0;B<(1<<k);B++){
     int v0=v;
     for(int i=0;i<k;i++){
      int h=wh[i],a=1+(h==1),b=h^a;
      if(B>>i&1)swap(a,b);
      v0+=(a-1)*P[G[2*i]]+(b-1)*P[G[2*i+1]];
     }
     fail&=!full[v0];
    }
    projected|=fail;
   }
   if(projected)bad.push_back(A);
  }
  unsigned n=maxProb(bad,m);
  for(int x:G)cout<<x<<" ";
  cout<<K<<" "<<bad.size()<<" "<<n<<"\n";
  }
 }
}
