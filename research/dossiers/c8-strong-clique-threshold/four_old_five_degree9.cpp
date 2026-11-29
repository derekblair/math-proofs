#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using G=array<unsigned,13>;
using J=array<unsigned,7>;
int bc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
int bit[7][7];
bool c8(const G&A,int n){
 for(int r=0;r<=n-8;r++){
  function<bool(int,unsigned,int)> go=[&](int v,unsigned Q,int d){
   if(d==7)return bool(A[v]&(1u<<r));
   for(unsigned X=A[v]&Q;X;X&=X-1)if(go(lo(X),Q^(X&-X),d+1))return true;
   return false;
  };
  if(go(r,((1u<<n)-1)^((1u<<(r+1))-1),0))return true;
 }
 return false;
}
G add(G A,int n,unsigned N){
 A[n]=N;
 for(unsigned X=N;X;X&=X-1)A[lo(X)]|=1u<<n;
 return A;
}
bool fc(const G&A,int s){
 unsigned C=1;for(int k=0;k<s;k++)for(int v=0;v<s;v++)if(C>>v&1)C|=A[v];
 if(C!=(1u<<s)-1)return false;
 array<int,128>memo;memo.fill(-1);memo[0]=1;
 function<bool(unsigned)> go=[&](unsigned M){
  if(memo[M]>=0)return bool(memo[M]);
  int v=lo(M);unsigned R=M&(M-1);
  for(unsigned Q=A[v]&R;Q;Q&=Q-1)if(go(R^(Q&-Q))){memo[M]=1;return true;}
  memo[M]=0;return false;
 };
 for(int v=0;v<s;v++)if(!go(((1u<<s)-1)^(1<<v)))return false;
 return true;
}
bool cross(unsigned a,unsigned b,const J&R){
 for(;a;a&=a-1)if(R[lo(a)]&b)return true;
 return false;
}
bool enough(const vector<unsigned>&B,int need,const function<bool(unsigned,unsigned)>&compat){
 vector<unsigned> cur;
 function<bool(size_t)> go=[&](size_t l){
  if(int(cur.size())>=need)return true;
  for(size_t i=l;i<B.size();i++){
   if(!all_of(cur.begin(),cur.end(),[&](unsigned b){return compat(b,B[i]);}))continue;
   cur.push_back(B[i]);if(go(i))return true;cur.pop_back();
  }
  return false;
 };
 return go(0);
}
int main(){
 const int s=5,K=(1<<s)-1;
 int k=0;vector<pair<int,int>>E;
 for(int x=0;x<s;x++)for(int y=x+1;y<s;y++){bit[x][y]=bit[y][x]=1<<k++;E.push_back({x,y});}
 array<int,5>P{};iota(P.begin(),P.end(),0);vector<array<int,21>> images;
 do{array<int,21>M{};for(int i=0;i<10;i++)M[i]=bit[P[E[i].first]][P[E[i].second]];images.push_back(M);}while(next_permutation(P.begin(),P.end()));
 vector<char>seen(1<<10);
 array<int,13> T{},P1{},P4{},P5{};int tuples=0;
 for(unsigned F=0;F<(1<<10);F++){
  int C=bc(F);if(C!=10||seen[F])continue;
  G A{};for(unsigned x=F;x;x&=x-1){auto[i,j]=E[lo(x)];A[i]|=1<<j;A[j]|=1<<i;}
  if(!fc(A,s))continue;
  for(auto& p:images){unsigned x=0;for(unsigned q=F;q;q&=q-1)x|=p[lo(q)];seen[x]=1;}
  T[C]++;
  J j4{},j5{},j6{},H{};
  for(int x=0;x<s;x++){
   H[x]=A[x];
   function<void(int,unsigned,int)> go=[&](int y,unsigned R,int d){
    if(d==4)j4[x]|=1<<y;
    if(d==5)j5[x]|=1<<y;
    if(d==6){j6[x]|=1<<y;return;}
    for(unsigned Q=A[y]&R;Q;Q&=Q-1)go(lo(Q),R^(Q&-Q),d+1);
   };
   go(x,K^(1u<<x),0);
  }
  vector<unsigned> masks,usable;
  array<vector<unsigned>,128> pools;
  for(unsigned m=0;m<=K;m++)if(!cross(m,m,j6))masks.push_back(m);
  for(unsigned a:masks){
   for(unsigned b:masks){unsigned u=K^(a|b);if(!cross(u,u,H)&&!cross(a,b,j5))pools[a].push_back(b);}
   if(enough(pools[a],16-C-bc(a),[&](auto a,auto b){return !cross(a,b,j4);}))usable.push_back(a);
  }
  if(usable.empty())continue;
  P1[C]++;
  bool has=false,hasPetals=false;
  array<unsigned,4> z{};
  function<void(G,int,size_t)> test=[&](G B,int i,size_t low){
   if(i==4){
    has=true;tuples++;
    for(int x=0;x<4;x++){
     int need=16-C-bc(z[x]);if(need<=0)continue;
     vector<unsigned> K;unsigned extra=1u<<(s+x);
     for(unsigned a:pools[z[x]])if(!c8(add(B,s+4,a|extra),s+5))K.push_back(a);
     if(!enough(K,need,[&](unsigned a,unsigned b){
      return !c8(add(add(B,s+4,a|extra),s+5,b|extra),13);
     }))return;
    }
    hasPetals=true;
    return;
   }
   for(size_t j=low;j<usable.size();j++){
    G D=add(B,s+i,usable[j]);
    if(c8(D,s+1+i))continue;
    z[i]=usable[j];test(D,i+1,j);
   }
  };
  test(A,0,0);
  P4[C]+=has;P5[C]+=hasPetals;
 }
 assert(T[10]==1 && P1[10]==1 && P4[10]==1 && P5[10]==0);
 for(int C=10;C<=10;C++)cout<<C<<' '<<T[C]<<' '<<P1[C]<<' '<<P4[C]<<' '<<P5[C]<<'\n';
 cout<<tuples<<" four-old contact placements, no full per-old petal stock\n";
}
