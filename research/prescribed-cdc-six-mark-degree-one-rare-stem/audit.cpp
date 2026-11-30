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

int main(int argc,char**argv){
 int k=atoi(argv[1]);assert(k==2||k==3);
 vector<pair<int,int>> E;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(a||b!=1)E.emplace_back(a,b);
 vector<array<int,9>> W;
 for(int j=1;j<256;j++){
  int z[5]={};for(int i=1;i<5;i++)z[i]=(j>>(2*i-2))&3;
  array<int,9> r{};
  for(int i=0;i<9;i++){auto[a,b]=E[i];r[i]=(array<int,4>{0,2,1,3})[z[a]^z[b]];}
  W.push_back(r);
 }
 vector<bool> rank(P[9]);
 for(int i=0;i<P[9];i++){
  array<int,9> h{};int z=i;for(int&c:h)c=z%3+1,z/=3;
  rank[i]=none_of(W.begin(),W.end(),[&](auto r){
   for(int j=0;j<9;j++)if(r[j]&&r[j]!=h[j])return false;return true;});
 }
 vector<vector<int>> group;vector<string> keys;vector<int> sizes,flags;vector<int> G(2*k);
 while(cin>>G[0]){
  for(int i=1;i<2*k;i++)cin>>G[i];
  vector<int> T;
  for(int j=0;j<9;j++)if(find(G.begin(),G.end(),j)==G.end())T.push_back(j);
  vector<int> masks{0};
  if(k==3&&G==vector<int>{0,4,1,7,3,8})masks.push_back(3);
  if(k==3&&G==vector<int>{0,8,1,7,5,6})masks.push_back(7);
  for(int keep:masks){
   group.push_back(G);int m=T.size()+popcount(unsigned(keep));sizes.push_back(m);flags.push_back(keep);
   string key(P[m],'0');
   for(int p=0;p<P[m];p++){
    int v=0,n=p;for(int j:T)v+=(n%3)*P[j],n/=3;
    vector<int> K(k);for(int j=0;j<k;j++)if(keep>>j&1)K[j]=n%3+1,n/=3;
    auto fork=[&](auto self,int d,int x)->bool{
     if(d==k)return rank[x];
     bool any=false;for(int l=1;l<=3;l++)for(int r=1;r<=3;r++)
      if(l!=r&&(!K[d]||(l^r)==K[d]))
       any|=self(self,d+1,x+(l-1)*P[G[2*d]]+(r-1)*P[G[2*d+1]]);
     return any;
    };
    // Project out unknown parent hues adversarially, but orient known pairs existentially.
    auto adversary=[&](auto self,int d)->bool{
     if(d==k)return !fork(fork,0,v);
     if(K[d])return self(self,d+1);
     bool bad=false;for(int h=1;h<=3;h++){K[d]=h;bad|=self(self,d+1);}
     K[d]=0;return bad;
    };
    if(adversary(adversary,0))key[p]='1';
   }
   keys.push_back(key);
  }
 }
 assert(keys.size()==(k==2?42:127));
 vector<int> best(keys.size());
 for(int m:{3,5,6}){
  vector<int>I;for(int i=0;i<int(keys.size());i++)if(sizes[i]==m)I.push_back(i);
  if(I.empty())continue;
  for(auto T:shapes(((1u<<m)-1)^1)){
   vector<Fast> F;assert(flatten(T,F)==0&&F.size()==2*m-3);
   for(int k=(1<<F.size())-1;k>=0;k--){
    auto L=enumerate(F,0,1,k);int power=m-2+popcount(unsigned(k));
    assert(L.size()==(1u<<power));
    vector<int> c(I.size());
    for(int h:L)for(int j=0;j<int(I.size());j++)c[j]+=keys[I[j]][h]=='1';
    for(int j=0;j<int(I.size());j++)best[I[j]]=max(best[I[j]],c[j]<<(16-power));
   }
  }
 }
 for(int j=0;j<int(keys.size());j++){
  for(int i:group[j])cout<<i<<" ";
  cout<<flags[j]<<" "<<keys[j]<<" "<<best[j]<<"\n";
 }
}
