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
 vector<array<int,6>> group;vector<string> keys;vector<int> sizes,flags;array<int,6> G{};
 while(cin>>G[0]>>G[1]>>G[2]>>G[3]>>G[4]>>G[5]){
  group.push_back(G);vector<int> T;
  for(int j=0;j<10;j++)if(find(G.begin(),G.end(),j)==G.end())T.push_back(j);
  int keep=(G==array<int,6>{0,7,1,6,5,8})?3:0;
  int m=4+popcount(unsigned(keep)), limit=P[m];sizes.push_back(m);flags.push_back(keep);
  string key(limit,'0');
  for(int p=0;p<limit;p++){
   int v=0,n=p;for(int j:T)v+=(n%3)*P[j],n/=3;
   array<int,3> K{};for(int j=0;j<3;j++)if(keep>>j&1)K[j]=n%3+1,n/=3;
   for(int a=1;a<=3;a++)if(!K[0]||a==K[0])
    for(int b=1;b<=3;b++)if(!K[1]||b==K[1])
     for(int c=1;c<=3;c++)if(!K[2]||c==K[2]){
      bool fail=true;
      for(int x=1;x<=3;x++)if(x!=a)
       for(int y=1;y<=3;y++)if(y!=b)
        for(int z=1;z<=3;z++)if(z!=c)
         fail&=!rank[v+(x-1)*P[G[0]]+((x^a)-1)*P[G[1]]+
                      (y-1)*P[G[2]]+((y^b)-1)*P[G[3]]+
                      (z-1)*P[G[4]]+((z^c)-1)*P[G[5]]];
      if(fail)key[p]='1';
     }
  }
  keys.push_back(key);
 }
 assert(keys.size()==40);
 vector<int> best(keys.size());
 for(int m:{4,6}){
  vector<int> I;for(int i=0;i<40;i++)if(sizes[i]==m)I.push_back(i);
  auto all=shapes(((1u<<m)-1)^1);
  assert(all.size()==(m==4?3:105));
  for(auto T:all){
   vector<Fast> F;assert(flatten(T,F)==0&&F.size()==2*m-3);
   for(int k=0;k<(1<<(2*m-3));k++){
    auto L=enumerate(F,0,1,k);
    int power=m-2+popcount(unsigned(k));
    assert(L.size()==(1u<<power));
    vector<int> count(I.size());
    for(int c:L)for(int j=0;j<I.size();j++)count[j]+=keys[I[j]][c]=='1';
    for(int j=0;j<I.size();j++)best[I[j]]=std::max(best[I[j]],count[j]<<(16-power));
   }
  }
 }
 for(int j=0;j<40;j++){
  assert(best[j]<=12288);
  for(int i:group[j])cout<<i<<" ";
  cout<<flags[j]<<" "<<keys[j]<<" "<<best[j]<<"\n";
 }
}
