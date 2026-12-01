#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
using U=unsigned __int128; using V=uint64_t;
int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll(x>>64);}
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(x>>64);}
constexpr int n=68,m=35; const U all=(U(1)<<68)-1;
U C[m+1],adj[n];int sz[m+1],add[n][n];
int plus(int a,int b){return 4*((a/4+b/4)%17)+((a%4)^(b%4));}
int neg(int a){return 4*((17-a/4)%17)+a%4;}
U tr(U A,int i){U P=0;while(A){P|=U(1)<<add[i][ctz(A)];A&=A-1;}return P;}
bool triangle(U A){for(U R=A;R;R&=R-1)if(A&tr(A,ctz(R)))return true;return false;}
bool ind(U A,int k){
 if(!k)return true;if(pop(A)<k)return false;
 int j=ctz(A);U rest=A&(A-1);
 return ind(rest&~adj[j],k-1)||ind(rest,k);
}
void go(int i,U A,V sig,int d){
 bool max=1;
 for(int j=1;j<=m;j++)if(!(A&C[j])&&!triangle(A|C[j])){max=0;break;}
 if(max){
  for(int j=0;j<n;j++)adj[j]=tr(A,j);
  if(!ind(all&~(A|1),14))printf("possible %llu\n",(unsigned long long)sig);
 }
 for(;i<=m;i++)if(d+sz[i]<=15&&!triangle(A|C[i]))
  go(i+1,A|C[i],sig|(V(1)<<i),d+sz[i]);
}
int main(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)add[i][j]=plus(i,j);
 U seen=1;int j=0;
 for(int i=1;i<n;i++)if(!(seen>>i&1)){
  ++j;C[j]=(U(1)<<i)|(U(1)<<neg(i));sz[j]=pop(C[j]);seen|=C[j];
 }
 assert(j==m);go(1,0,0,0);
}
