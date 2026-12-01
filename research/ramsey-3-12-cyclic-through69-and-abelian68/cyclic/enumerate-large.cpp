#include <bit>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cassert>
#include <numeric>
using U=unsigned __int128;
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(x>>64);}
int ctz(U x){return (uint64_t)x ? __builtin_ctzll((uint64_t)x) : 64+__builtin_ctzll(x>>64);}
int n,m; U D,adj[90],doub[46],linkx[46][46];
size_t nodes,leaves; int maxdeg;
int dist(int i){i=(i%n+n)%n;return std::min(i,n-i);}
U mask; int del; size_t contenders,orbits;
U iset(U C,int k){
 if(k==0)return 0;
 while(pop(C)>=k){
  U x=C&-C;C^=x;
  U w=iset(C&~adj[ctz(x)],k-1);
  if(w!=~U(0))return w|x;
 }
 return ~U(0);
}
void test(U S){
 // For maximality, every missing distance must have a forbidden two-
 // or three-distance set with its other members already selected.
 for(U C=D^S;C;C&=C-1){
  int j=ctz(C);U Q=S;
  if(doub[j]&S)continue;
  for(;Q;Q&=Q-1)if(linkx[j][ctz(Q)]&S)break;
  if(!Q)return;
 }
 ++leaves;
 int d=0;for(U C=S;C;C&=C-1)d+=(ctz(C)*2==n?1:2);
 maxdeg=std::max(maxdeg,d);
 if((n-del)*(d-11)>del*d)return;
 for(int i=0;i<n;i++){adj[i]=0;for(int j=0;j<n;j++)if(S>>dist(i-j)&1)adj[i]|=U(1)<<j;}
 int k=12;while(del*k >= (k-11)*n)++k; if(iset(mask&~(adj[0]|1),k-1)!=~U(0))return;
 ++contenders;
 for(int z=2;z<n;z++)if(std::gcd(z,n)==1){
  U P=0;for(U Q=S;Q;Q&=Q-1)P|=U(1)<<dist(ctz(Q)*z);
  if(P<S)return;
 }
 ++orbits; printf("mask n=%d %llu\n",n,(unsigned long long)S);

}
void run(U S,U C){
 ++nodes;test(S);
 while(C){
  U x=C&-C;C^=x;int i=ctz(x);U Q=C&~doub[i];
  for(U K=S;K;K&=K-1)Q&=~linkx[i][ctz(K)];
  run(S|x,Q);
 }
}
int main(){
 for(n=53;n<=69;n++){
  m=n/2;del=n-53;mask=(U(1)<<n)-1;contenders=orbits=0;D=(U(2)<<m)-2;std::fill(doub,doub+46,0);
  for(auto& L:linkx)std::fill(L,L+46,0);
  U self=0;
  for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){
   int a=dist(i),b=dist(j),c=dist(i-j);
   if(a==b&&b==c)self|=U(1)<<a;
   else if(a==b||b==c||a==c){
     int r=(a==b||a==c)?a:b, s=(a==b)?c:((a==c)?b:a);doub[r]|=U(1)<<s;doub[s]|=U(1)<<r;
   }else{
     linkx[a][b]|=U(1)<<c;linkx[b][a]|=U(1)<<c;linkx[a][c]|=U(1)<<b;
     linkx[c][a]|=U(1)<<b;linkx[b][c]|=U(1)<<a;linkx[c][b]|=U(1)<<a;
   }
  }
  D&=~self;nodes=leaves=maxdeg=0;run(0,D);
  printf("n=%d all=%zu maximal=%zu maxdeg=%d contenders=%zu representatives=%zu\n",n,nodes,leaves,maxdeg,contenders,orbits);fflush(stdout);
 }
}
