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
 for(int shape:{5,6})for(int sign=0;sign<=(shape==5);sign++){
  array<int,8>X=shape==6?array<int,8>{0,1,2,4,8,16,32,63}:array<int,8>{0,1,2,3,16,20,24,28};
  int negative=sign?3:7;
  Row q0{};for(int y=0;y<128;y++){
    int n=0;for(int j=0;j<8;j++)n+=(chi(X[j],y)*(j==negative?-1:1)<0);
    assert(n&1);q0[y]=(n>>1)&1;
  }
  for(int dim:{0,5,6}){
   long long w=0,ok=0,through=0,common=0;
   auto check=[&](int a,int b,int c,int w1,int w2,int w3){
     Row q=q0;
     for(int y=0;y<128;y++)
       if((chi(y,a)<0)==w1&&(chi(y,b)<0)==w2&&(chi(y,c)<0)==w3&&dim)q[y]^=1;
     if(rankq(q)!=6)return;
     ++w;
     for(int& x:q)x=1-2*x;
     H(q);bool zero=true;
     for(int i=0;i<8;i++){
       int v=q[X[i]];zero&=v==0;
       if(v&&v!=16*(i==negative?-1:1))return;
     }
     ++ok;through+=zero;
     for(int l=0;l<128;l++)if(!q[l]!=!q[0])for(int f:{1,-1}){
       bool good=true;
       for(int i=0;i<8;i++)if(q[X[i]]+f*q[X[i]^l]!=16*(i==negative?-1:1)){good=false;break;}
       common+=good;
     }
   };
   if(!dim)check(0,0,0,0,0,0);
   if(dim==5)for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b)
     for(int u=0;u<2;u++)for(int v=0;v<2;v++)check(a,b,0,u,v,0);
   if(dim==6)for(int a=1;a<128;a++)for(int b=0;b<128;b++)for(int u=0;u<2;u++)
     for(int v=0;v<2;v++)check(a,b,0,u,v,0);
   if(shape==5){
     assert(w==(dim==5?7168:dim==6?43008:0)&&ok==0&&through==0&&common==0);
   }else if(dim==6){
     assert(w==56960&&ok==256&&through==ok);
   }else{
     assert(w==(dim==0?1:9324)&&ok==0&&through==0&&common==0);
   }
   printf("shape %d signs %d hull %d rank6 %lld pass %lld alloff %lld common lifts %lld\n",shape,sign,dim,w,ok,through,common);
  }
 }
}
