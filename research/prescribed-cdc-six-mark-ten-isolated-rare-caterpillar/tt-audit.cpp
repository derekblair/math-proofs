// Independent direct projected dual search and literal probability enumeration.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <memory>
#include <vector>
using namespace std;
constexpr array<int,10> P{1,3,9,27,81,243,729,2187,6561,19683};
struct N{int tag;shared_ptr<N>L,R;};using Ptr=shared_ptr<N>;
vector<Ptr> shapes(unsigned U){
 if(popcount(U)==1)return {make_shared<N>(N{countr_zero(U),{}, {}})};
 vector<Ptr> S;unsigned low=U&-U;
 for(unsigned A=(U-1)&U;A;A=(A-1)&U)if(A&low)
  for(auto L:shapes(A))for(auto R:shapes(U^A))S.push_back(make_shared<N>(N{-1,L,R}));
 return S;
}
struct Fast{int tag,L,R;};
int flatten(Ptr T,vector<Fast>&G){
 int i=G.size();G.push_back({T->tag,-1,-1});
 if(T->tag<0){int a=flatten(T->L,G),b=flatten(T->R,G);G[i].L=a;G[i].R=b;}
 return i;
}
vector<int> enumerate(vector<Fast>const&G,int i,int s,int M){
 vector<int> S;auto T=G[i];
 for(int x=1;x<=3;x++)if((x!=s)==bool(M>>i&1)){
  if(T.tag>=0)S.push_back((x-1)*P[T.tag]);
  else for(int u=1;u<=3;u++)if(u!=x){
   auto L=enumerate(G,T.L,u,M),R=enumerate(G,T.R,x^u,M);
   for(int a:L)for(int b:R)S.push_back(a+b);
  }
 }
 return S;
}
int main(){
 vector<pair<int,int>> E;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)E.emplace_back(a,b);
 vector<array<int,10>> W;
 for(int j=1;j<256;j++){
  int z[5]={};for(int i=1;i<5;i++)z[i]=(j>>(2*i-2))&3;
  array<int,10> r{};
  for(int i=0;i<10;i++){auto [a,b]=E[i];r[i]=(array<int,4>{0,2,1,3})[z[a]^z[b]];}
  W.push_back(r);
 }
 vector<bool> rank(59049);
 for(int i=0;i<59049;i++){
  array<int,10> h{};int z=i;for(int&c:h)c=z%3+1,z/=3;
  rank[i]=none_of(W.begin(),W.end(),[&](auto r){
   for(int j=0;j<10;j++)if(r[j]&&r[j]!=h[j])return false;return true;});
 }
 vector<array<int,4>> group;vector<string> keys;array<int,4> G{};
 while(cin>>G[0]>>G[1]>>G[2]>>G[3]){
  group.push_back(G);string key(729,'0');vector<int>T;
  for(int j=0;j<10;j++)if(find(G.begin(),G.end(),j)==G.end())T.push_back(j);
  for(int p=0;p<729;p++){
   int v=0,n=p;for(int j:T)v+=(n%3)*P[j],n/=3;
   for(int s=1;s<=3;s++)for(int t=1;t<=3;t++){
    vector<int> a,b;for(int z=1;z<=3;z++){if(z!=s)a.push_back(z-1);if(z!=t)b.push_back(z-1);}
    bool fail=true;
    for(int i:{0,1})for(int j:{0,1}){
     int u=v+a[i]*P[G[0]]+a[1-i]*P[G[1]]+b[j]*P[G[2]]+b[1-j]*P[G[3]];
     fail&=!rank[u];
    }
    if(fail)key[p]='1';
   }
  }
  keys.push_back(key);
 }
 assert(keys.size()==11);
 array<int,11> max{};
 auto all=shapes(62);assert(all.size()==105);
 for(auto T:all){
  vector<Fast> F;assert(flatten(T,F)==0&&F.size()==9);
  for(int k=0;k<512;k++){
   auto L=enumerate(F,0,1,k);
   int power=4+popcount(unsigned(k));
   assert(L.size()==(1u<<power));
   array<int,11> count{};
   for(int c:L)for(int j=0;j<11;j++)count[j]+=keys[j][c]=='1';
   for(int j=0;j<11;j++)max[j]=std::max(max[j],count[j]<<(16-power));
  }
 }
 for(int j=0;j<11;j++){
  assert(max[j]<=16384);
  for(int i:group[j])cout<<i<<" ";
  cout<<keys[j]<<" "<<max[j]<<"\n";
 }
}
