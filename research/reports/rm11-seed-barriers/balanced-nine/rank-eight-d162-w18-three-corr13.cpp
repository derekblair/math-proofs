#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
using namespace std;
using Row=array<int,128>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
bool pal(int z){return z==12||z==-4||z==-20||z==-36;}
int rankq(Row p){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)p[x]^=p[x^d];
 for(unsigned x=0;x<128;x++)if(popcount(x)>2&&p[x])return -1;
 int r=0,R[7]={};
 for(int i=0;i<7;i++){
  int x=0;for(int j=0;j<7;j++)if(j!=i)x|=p[(1<<i)^(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;r++;break;}}
 }
 return r;
}
int main(){
 int b[5],s[5],k;
 long long forms=0,placements=0,scalar=0,quad=0,pins=0;
 while(scanf("%d",&b[0])==1){
  for(int i=1;i<5;i++)if(scanf("%d",&b[i])!=1)return 1;
  for(int i=0;i<5;i++)if(scanf("%d",&s[i])!=1)return 1;
  if(scanf("%d",&k)!=1)return 1;
  if(k!=3)continue;
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;for(int i=0;i<5;i++)v[b[i]]=s[i];H(v);
  Row a{};int xor0=0,n=0;
  for(int x=0;x<128;x++){
   a[x]=(-v[x]+130)%3-1;
   if(a[x]){xor0^=x;++n;}
  }
  if(n!=59)continue;
  ++forms;
  Row A=a;H(A);
  for(int x=0;x<128;x++)for(int y=x+1;y<128;y++){
   int z=x^y^xor0;
   if(z<=y||int(!a[x])+int(!a[y])+int(!a[z])>1)continue;
   array<int,3>X{x,y,z};
   for(int f:{1,-1})for(int g:{1,-1})for(int h:{1,-1}){
    array<int,3>F{f,g,h};bool ok=true;
    for(int i=0;i<3;i++)if(a[X[i]]&&a[X[i]]!=F[i])ok=false;
    if(!ok)continue;
    ++placements;
    Row q{};
    for(int u=0;u<128;u++){
     int t=0;for(int i=0;i<3;i++)t+=F[i]*chi(X[i],u);
     int c=2*A[u]-6*t;
     if(!pal(c)&&!pal(-c)){ok=false;break;}
     q[u]=!pal(c);
    }
    if(!ok)continue;
    ++scalar;
    if(rankq(q)!=6)continue;
    ++quad;
    for(int& w:q)w=1-2*w;
    H(q);
    for(int i=0;i<3;i++)if(q[X[i]]!=16*F[i]&&(q[X[i]]||!a[X[i]]))ok=false;
    pins+=ok;
   }
  }
 }
 printf("forms %lld candidates %lld scalar %lld rank %lld pins %lld\n",forms,placements,scalar,quad,pins);
 assert(forms==6&&pins==0);
}
