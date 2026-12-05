#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
using namespace std;
using Row=array<int,128>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
int rankq(Row q){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)q[x]^=q[x^d];
 for(unsigned x=0;x<128;x++)if(q[x]&&popcount(x)>2)return -1;
 int r=0,R[7]={};
 for(int i=0;i<7;i++){
  int a=0;for(int j=0;j<7;j++)if(i!=j)a|=q[(1<<i)^(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(a>>j&1){if(R[j])a^=R[j];else{R[j]=a;r++;break;}}
 }
 return r;
}
int main(){
 array<int,10>X{0,1,2,3,64,68,72,80,96,124};
 for(int signs:{0,1}){
  Row q0{};
  array<int,10>S{};S.fill(1);
  if(signs){S[3]=-1;S[9]=-1;}
  for(int y=0;y<128;y++){
   int n=0;for(int i=0;i<10;i++)n+=S[i]*chi(X[i],y)<0;
   assert(!(n&1));q0[y]=1^((n>>1)&1);
  }
  const auto side=signs;
  if(side)for(int y=0;y<128;y++){
    int T=0;for(int i=0;i<10;i++)T+=S[i]*chi(X[i],y);
    assert(abs(T)==2||abs(T)==6);
  }
  for(int dim:{0,5}){
   int q6=0,pin=0,allo=0, even=0, odd=0;
   auto check=[&](int a,int b,int u,int v){
    Row q=q0;
    if(dim)for(int y=0;y<128;y++)q[y]^=(chi(a,y)<0)==u&&(chi(b,y)<0)==v;
    if(rankq(q)!=6)return;
    ++q6;
    for(int&z:q)z=1-2*z;
    H(q);int h=0;
    for(int i=0;i<10;i++)if(q[X[i]]){
     if(q[X[i]]!=16*S[i])return;
     h++;
    }
    ++pin;allo+=h==0;
    for(int l=0;l<128;l++)if(!q[l]!=!q[0])for(int f:{1,-1}){
      bool ok=true;
      int free[2]={},oddn[2]={};
      for(int i=0;i<10;i++){
       bool a=q[X[i]]+f*q[X[i]^l]==16*S[i];
       bool b=q[X[i]]-f*q[X[i]^l]==16*S[i];
       if(!a&&!b){ok=false;break;}
       if(a&&b)free[i<4?0:1]++;
       if(!a&&b)oddn[i<4?0:1]^=1;
      }
      if(ok){even+=(free[0]||!oddn[0])&&(free[1]||!oddn[1]);
             odd+=(free[0]||oddn[0])&&(free[1]||oddn[1]);}
    }
    if(dim) {
      int peak=0;int R[7]={},r=0,base=-1;
      for(int y=0;y<128;y++)if((chi(a,y)<0)==u&&(chi(b,y)<0)==v){
       int T=0;for(int i=0;i<10;i++)T+=S[i]*chi(X[i],y);
       if(abs(T)!=6)continue;
       ++peak;
       if(base<0)base=y;
       int x=y^base;
       for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;r++;break;}}
      }
      assert(peak==0&&r==0);
    }
   };
   if(!dim)check(0,0,0,0);
   else for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b)
    for(int u=0;u<2;u++)for(int v=0;v<2;v++)check(a,b,u,v);
   assert(q6==(dim?9324:1)&&pin==(signs&&dim?15:0)&&allo==0);
   printf("signs %d hull %d side rank 6 %d pin %d alloff %d. common-parity %d %d\n",signs,dim,q6,pin,allo,even,odd);
  }
 }
}
