#include <cstdint>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using H=array<int,3>; using K=array<H,3>; using Q=array<int,5>;
int mod(int a){ return (a%3+3)%3; }
H rot(H a,int r){return {a[mod(-r)],a[mod(1-r)],a[mod(2-r)]};}
H neg(H a){return {a[0],a[2],a[1]};}
H defect(H G,H J){int a=G[0]-J[0],b=G[1]-J[1];assert((b-a)%3==0);int h=(b-a)/3;H z{h+a,h,h-b};return min(z,min(H{z[1],z[2],z[0]},H{z[2],z[0],z[1]}));}
int main(int argc,char**argv){
 assert(argc==3);
 ifstream a(argv[1]),b(argv[2]);assert(a&&b);K k{};map<K,int> keys;int j=0;
 while(a>>k[0][0]){for(int i=1;i<9;i++)assert(a>>k[i/3][i%3]);assert(keys.emplace(k,j++).second);}
 assert(j==35);
 set<int> checked;while(b>>j)checked.insert(j);
 array<vector<H>,3> T;
 for(int x=0;x<=10;x++)for(int y=0;y<=10;y++){int z=27-x-y;if(0<=z&&z<=10)T[mod(y+2*z)].push_back({x,y,z});}
 const array<Q,5> sums{{{0,0,0,0,0},{0,0,0,0,1},{0,0,0,1,1},{0,0,0,1,2},{0,0,1,1,2}}};
 vector<pair<int,int>> E;for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)E.emplace_back(x,y);
 for(auto S:sums){
  uint64_t all=0,flatonly=0,hit=0;map<uint64_t,uint64_t> rest;
  array<array<H,5>,5> M{};
  auto dfs=[&](auto&& self,int i)->void{
   if(i<10){auto [x,y]=E[i];for(H t:T[mod(S[y]-S[x])]){M[x][y]=t;M[y][x]=neg(t);self(self,i+1);}return;}
   all++;uint64_t choices=0;
   for(auto [x,y]:E)if(S[x]==S[y]&&M[x][y]!=(H{9,9,9})){
    for(int r=0;r<2;r++)for(int sign=0;sign<2;sign++){
     int e=r?y:x,a=r?x:y;H ea=sign?neg(M[e][a]):M[e][a];
     int s=int(find(ea.begin(),ea.end(),7)-ea.begin());assert(s<3);
     K t{};int z=0;
     for(int v=0;v<5;v++)if(v!=a&&v!=e){H J=M[e][v],G=M[a][v];if(sign){J=neg(J);G=neg(G);}t[z++]=defect(rot(G,s),J);}
     sort(t.begin(),t.end());choices|=uint64_t(1)<<keys.at(t);
    }
   }
   if(!choices){flatonly++;return;}
   for(int v:checked)if((choices>>v)&1){hit++;return;}
   rest[choices]++;
  };
  dfs(dfs,0);
  for(int n:S)cout<<n;cout<<" raw "<<all<<" no-10x10 "<<flatonly<<" covered "<<hit<<" outstanding "<<all-flatonly-hit<<" masks "<<rest.size()<<"\n";
  for(auto [mask,n]:rest){cout<<"MASK "<<mask<<" "<<n<<"\n";}
 }
}
