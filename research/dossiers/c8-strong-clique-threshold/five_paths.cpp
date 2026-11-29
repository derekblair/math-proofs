#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
using namespace std;
int bc(unsigned v){return __builtin_popcount(v);}
int first(unsigned v){return __builtin_ctz(v);}
int main(){
 int B[5][5]{},k=0;for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)B[x][y]=B[y][x]=1<<k++;
 array<int,4>T{},W{};
 for(unsigned m=0;m<1024;m++)if(bc(m)<=3){
  unsigned h=1023^m;
  function<bool(unsigned)> pm=[&](unsigned S){
   if(!S)return true;
   int x=first(S);S&=S-1;
   for(unsigned Q=S;Q;Q&=Q-1)if((h&B[x][first(Q)])&&pm(S^(Q&-Q)))return true;
   return false;
  };
  bool f=true;for(int x=0;x<5;x++)if(!pm(31^(1u<<x)))f=false;
  if(!f)continue;
  unsigned P3=0,P4=0;
  for(int x=0;x<5;x++)for(int y=x+1;y<5;y++){
   for(int a=0;a<5;a++)if(a!=x&&a!=y&&(h&B[x][a]))
    for(int b=0;b<5;b++)if(b!=x&&b!=y&&b!=a&&(h&B[a][b])){
     if(h&B[b][y])P3|=B[x][y];
     int z=first(31^((1u<<x)|(1u<<y)|(1u<<a)|(1u<<b)));
     if((h&B[b][z])&&(h&B[z][y]))P4|=B[x][y];
    }
  }
  for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)for(int z=y+1;z<5;z++)
   assert(h&(B[x][y]|B[x][z]|B[y][z]));
  assert((P3|P4)==1023);
  if(bc(m)<=2)assert(P3==1023);
  if(bc(m)<=1)assert(P4==1023);
  if(P3!=1023){assert(bc(1023^P4)<=1);W[bc(m)]++;}
  T[bc(m)]++;
 }
 assert((T==array<int,4>{1,10,45,90}));
 for(int m=0;m<4;m++)cout<<m<<' '<<T[m]<<' '<<W[m]<<'\n';
}
