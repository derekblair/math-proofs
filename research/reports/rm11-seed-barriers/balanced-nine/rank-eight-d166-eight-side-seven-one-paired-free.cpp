#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
int chi(int p,int y){return 1-2*(popcount(unsigned(p&y))&1);}
bool allow(int x){return x==12||x==-4||x==-20||x==-36;}
array<int,128>A,a;
array<int,7>caps,cnt;
vector<int>P,N,X;
int neg,pairX,pairSign;
int signAt(int x){return x==pairX?pairSign:a[x];}
int arank(){
 int r=0,u[7]={};
 for(int v:X){v^=X[0];for(int i=6;i>=0;i--)if(v>>i&1){if(u[i])v^=u[i];else{u[i]=v;r++;break;}}}
 return r;
}
long long candidates[2],pointwise[2],quad[2],bent[2];
void check(){
 int i=neg/2;++candidates[i];

 unsigned xx=0;for(int x:X)xx^=x;
 unsigned xa=0;for(int x=0;x<128;x++)if(a[x])xa^=x;
 if(xx!=xa)return;
 array<int,128> q{};
 for(int y=0;y<128;y++){
  int t=0;
  for(int x:X)t+=signAt(x)*chi(x,y);
  int z=2*A[y]-6*t;
  if(!allow(z)&&!allow(-z))return;
  q[y]=!allow(z);
 }
 ++pointwise[i];
 auto coef=q;
 for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(y&b)coef[y]^=coef[y^b];
 for(unsigned y=0;y<128;y++)if(coef[y]&&popcount(y)>2)return;
 int rows[7]={},r=0;
 for(int j=0;j<7;j++){
  int x=0;for(int k=0;k<7;k++)if(k!=j)x|=coef[(1<<j)^(1<<k)]<<k;
  for(int k=6;k>=0;k--)if(x>>k&1){if(rows[k])x^=rows[k];else{rows[k]=x;r++;break;}}
 }
 if(r!=6)return;
 ++quad[i];
 for(int& z:q)z=1-2*z;
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=q[x],c=q[x|d];q[x]=b+c;q[x|d]=b-c;}
 for(int j=0;j<128;j++)if(!q[j]!=!q[0])for(int t:{1,-1}){
   bool ok=true;
   for(int x:X)if((q[x]+t*q[x^j]!=16*signAt(x)&&q[x]-t*q[x^j]!=16*signAt(x))||(x==pairX&&q[x]==0)){ok=false;break;}
   bent[i]+=ok;
 }
}
void rec(int i,int left){
 int sum=0;for(int u=0;u<7;u++)sum+=caps[u]-cnt[u];if(sum<2*left)return;
 if(!left){
   for(int u=0;u<7;u++)if(!neg?(cnt[u]!=0&&cnt[u]!=2):(cnt[u]!=caps[u]&&!(cnt[u]==0&&caps[u]==2)))return;
   check();return;
 }
 for(int j=i;j+left<=int(P.size());j++){
  int x=P[j];
  bool good=true;
  for(int u=0;u<7;u++)if((x>>u&1)&&cnt[u]>=caps[u]){good=false;break;}
  if(!good)continue;
  for(int u=0;u<7;u++)cnt[u]+=x>>u&1;
  X.push_back(x);rec(j+1,left-1);X.pop_back();
  for(int u=0;u<7;u++)cnt[u]-=x>>u&1;
 }
}
int main(){
 for(int x=0;x<128;x++){
  int z=8-2*popcount(unsigned(x));
  a[x]=A[x]=(z%3+4)%3-1;
  int v=a[x]*chi(x,127);
  if(v==1)P.push_back(x);
  if(v==-1)N.push_back(x);
 }
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=A[x],c=A[x|d];A[x]=b+c;A[x|d]=b-c;}
 for(pairX=0;pairX<128;pairX++)if(!a[pairX]){
  neg=0;pairSign=chi(pairX,127);
  caps.fill(2);for(int u=0;u<7;u++)cnt[u]=pairX>>u&1;
  X={pairX};rec(0,6);
  neg=2;
  for(int x:N)for(int y:N)if(x<y){
   for(int u=0;u<7;u++)caps[u]=(x>>u&1)+(y>>u&1);
   X={pairX,x,y};rec(0,4);
  }
  cnt.fill(0);pairSign=-chi(pairX,127);
  for(int x:N){
   for(int u=0;u<7;u++)caps[u]=(x>>u&1)+(pairX>>u&1);
   X={pairX,x};rec(0,5);
  }
 }
 assert(candidates[0]==13755&&candidates[1]==677355);
 assert(pointwise[0]==5040&&pointwise[1]==129150);
 assert(quad[0]==5040&&quad[1]==108990&&bent[0]==0&&bent[1]==0);
 printf("peak completions %lld %lld; pointwise %lld %lld\n",candidates[0],candidates[1],pointwise[0],pointwise[1]);
 printf("rank-six quadratics %lld %lld; bent joins %lld %lld\n",quad[0],quad[1],bent[0],bent[1]);
}
