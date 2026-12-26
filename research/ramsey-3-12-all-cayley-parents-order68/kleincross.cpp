#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
using U=unsigned __int128; using V=uint64_t;
int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll(x>>64);}
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(x>>64);}
constexpr int n=68,m=51; const U all=(U(1)<<68)-1;
U C[m+1],adj[n],lut[n][9][256],layer;
int sz[m+1],rep[m+1],layerstop,order[m+1];
size_t count=0,visited=0;
int plus(int a,int b){return 4*((a/4+((a&1)?16:1)*(b/4))%17)+((a%4)^(b%4));}
int neg(int a){for(int j=0;j<n;j++)if(plus(a,j)==0)return j;assert(0);}
U tr(U A,int i){
 U B=0;for(int k=0;k<9;k++){B|=lut[i][k][unsigned(A&255)];A>>=8;}return B;
}
bool tri_extend(U A,int j){
 U B=A|C[j];return B&tr(B,rep[j]);
}
bool ind(U A,int k){
 if(k==0)return true;if(pop(A)<k)return false;
 int j=ctz(A);U rest=A&(A-1);
 return ind(rest&~adj[j],k-1)||ind(rest,k);
}
void go(int z,U A,V sig,int d){
 ++visited;
 bool max=true;
 for(int j=1;j<=m;j++)if(!(A&C[j])&&!tri_extend(A,j)){max=false;break;}
 if(max){
  for(int j=0;j<n;j++)adj[j]=tr(A,j);
  if(!ind(all&~(A|1),14)){
   ++count;printf("possible %llu\n",(unsigned long long)sig);
  }
 }
 bool checked=false;
 for(;z<=m;z++){
  int j=order[z];
  if(d+sz[j]>15||tri_extend(A,j))continue;
  if(z>layerstop&&!(A&~layer)&&!checked){
   for(int i=0;i<n;i+=2)adj[i]=tr(A,i);
   if(ind(layer&~(A|1),14))break;
   checked=true;
  }
  go(z+1,A|C[j],sig|(V(1)<<j),d+sz[j]);
 }
}
int main(){
 for(int i=0;i<n;i++)
  for(int k=0;k<9;k++)
   for(int t=0;t<256;t++)
    for(int b=0;b<8&&8*k+b<n;b++)if(t>>b&1)lut[i][k][t]|=U(1)<<plus(i,8*k+b);
 U seen=1;int j=0;
 for(int q=0;q<2;q++){
  for(int i=1;i<n;i++)if(i%2==q&&!(seen>>i&1)){
   ++j;C[j]=(U(1)<<i)|(U(1)<<neg(i));sz[j]=pop(C[j]);seen|=C[j];rep[j]=i;
  }
  if(!q)layerstop=j;
 }
 for(int i=0;i<n;i+=2)layer|=U(1)<<i;
 assert(j==m);
 for(int i=1;i<=layerstop;i++)order[i]=layerstop+1-i;
 for(int i=layerstop+1;i<=m;i++)order[i]=m+1-(i-layerstop);
 go(1,0,0,0);
 printf("literal %zu raw candidates %zu nodes\n",count,visited);
}
