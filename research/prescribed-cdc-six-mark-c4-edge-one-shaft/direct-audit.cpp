// Independent complete coverage from rooted label-set splits, cross-cut Cartesian
// hue products, and the 1023 normalized nonzero duals.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Edge=pair<int,int>;
using Codes=array<uint16_t,8>;
using Keys=array<int,8>;
constexpr int P[10]={1,3,9,27,81,243,729,2187,6561,19683};
array<bool,59049> rankOK{};
vector<array<int,1024>> masks;
array<vector<Codes>,1024> pieces;
vector<Edge> pairs;
set<Keys> bad;
uint64_t labelled=0,geometries=0,typed=0;

void prepare(){
 vector<Edge>M{{0,1},{0,2},{1,3},{2,3},{4,5}};
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(find(M.begin(),M.end(),Edge{a,b})==M.end())pairs.push_back({a,b});
 // Independent explicit D8 on 0,1,3,2, and S2 on 4,5.
 const int cyclic[]{0,1,3,2};
 for(int a=0;a<4;a++)for(int sign:{-1,1})for(int swap45=0;swap45<2;swap45++){
  int p[6]{};for(int j=0;j<4;j++)p[cyclic[j]]=cyclic[(a+4+sign*j)%4];
  p[4]=4+swap45;p[5]=5-swap45;
  array<int,10> S{};
  for(int i=0;i<10;i++){auto[x,y]=pairs[i];Edge A=minmax(p[x],p[y]);S[i]=find(pairs.begin(),pairs.end(),A)-pairs.begin();}
  array<int,1024> Q{};
  for(int j=0;j<1024;j++){
   int v=0;for(int i=0;i<10;i++)if(j>>i&1)v|=1<<S[i];
   Q[j]=min(v,v^1023);
  }
  masks.push_back(Q);
 }
 vector<array<int,10>> dual;
 for(int q=1;q<1024;q++){
  int z[6]={};for(int i=0;i<5;i++)z[i]=(q>>(2*i))&3;
  array<int,10> t{};
  for(int i=0;i<10;i++){auto[x,y]=pairs[i];t[i]=(array<int,4>{0,2,1,3})[z[x]^z[y]];}
  dual.push_back(t);
 }
 for(int v=0;v<59049;v++){
  int q=v;array<int,10> h{};for(int &t:h)t=q%3+1,q/=3;
  rankOK[v]=none_of(dual.begin(),dual.end(),[&](auto const&t){
   for(int i=0;i<10;i++)if(t[i]&&t[i]!=h[i])return false;return true;
  });
 }
}
const vector<Codes>& parts(int S){
 auto &R=pieces[S];if(!R.empty())return R;
 if(popcount(unsigned(S))==1){R.push_back(Codes{});return R;}
 int low=S&-S;
 for(int T=(S-1)&S;T;T=(T-1)&S)if(T&low){
  int U=S^T;
  for(auto a:parts(T))for(auto b:parts(U)){
   Codes C{};C[0]=S;
   int i=1;for(int v:a)if(v)C[i++]=v;for(int v:b)if(v)C[i++]=v;
   R.push_back(C);
  }
 }
 return R;
}
void examine(Codes const&clusters){
 ++labelled;
 array<int,7>K{};for(int j=0;j<7;j++)K[j]=min<int>(clusters[j+1],clusters[j+1]^1023);
 sort(K.begin(),K.end());
 vector<int> normalizer;
 for(int p=0;p<16;p++){
  array<int,7> t{};
  for(int j=0;j<7;j++)t[j]=masks[p][K[j]];
  sort(t.begin(),t.end());
  if(t<K)return;
  if(t==K)normalizer.push_back(p);
 }
 ++geometries;
 array<int,18>S{};
 for(int i=0;i<10;i++)S[i]=1<<i;
 for(int i=0;i<8;i++)S[10+i]=clusters[i];
 array<vector<int>,18> G;
 vector<Edge> tree;
 for(int i=0;i<18;i++)if(i!=10){
  int p=10;
  if(i!=0){
   for(int j=10;j<18;j++)if(S[j]!=S[i]&&(S[j]&S[i])==S[i]&&S[j]<S[p])p=j;
  }
  G[p].push_back(i);G[i].push_back(p);tree.emplace_back(i,p);
 }
 // Reusable directional half-tree colour-code sets, each incoming hue exact.
 array<vector<int>,18*18*4> memory;
 auto half=[&](auto self,int u,int v,int c)->vector<int> const&{
  auto &s=memory[(u*18+v)*4+c];
  if(!s.empty())return s;
  if(u<10){s.push_back((c-1)*P[u]);return s;}
  int X[2]{},j=0;
  for(int w:G[u])if(w!=v){assert(j<2);X[j++]=w;}
  assert(j==2);
  for(int a=1;a<=3;a++)if(a!=c){
   auto &A=self(self,X[0],u,a), &B=self(self,X[1],u,a^c);
   for(int x:A)for(int y:B)s.push_back(x+y);
  }
  return s;
 };
 for(auto [a,b]:tree){
  int z=min(S[a],S[a]^1023);bool pass=true;
  for(int p:normalizer)if(masks[p][z]<z){pass=false;break;}
  if(!pass)continue;
  ++typed;
  bool ok=false;
  auto &A=half(half,a,b,1);
  for(int c=1;c<=3&&!ok;c++){
   auto &B=half(half,b,a,c);
   for(int x:A){
    if(any_of(B.begin(),B.end(),[&](int y){return rankOK[x+y];})){ok=true;break;}
   }
  }
  if(!ok){
   Keys Y{};copy(K.begin(),K.end(),Y.begin());Y[7]=z;
   assert(bad.insert(Y).second);
  }
 }
}
int main(){
 prepare();
 constexpr int S=1022;
 // Stream the 9-leaf root split rather than caching the whole 2,027,025.
 for(int T=(S-1)&S;T;T=(T-1)&S)if(T&2){
  int U=S^T;
  for(auto a:parts(T))for(auto b:parts(U)){
   Codes C{};C[0]=S;int n=1;
   for(int x:a)if(x)C[n++]=x;
   for(int x:b)if(x)C[n++]=x;
   assert(n==8);examine(C);
  }
 }
 assert(labelled==2027025);
 cout<<"labelled "<<labelled<<" untyped representative "<<geometries<<" tagged long tested "<<typed<<" no-rank "<<bad.size()<<endl;
 for(auto s:bad){for(int z:s)cout<<z<<" ";cout<<endl;}
}
