#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using Row=array<int,128>;
int sg(int v){
 for(int p:{6,-2,-10,-18}){if(v==p)return 1;if(v==-p)return -1;}
 return 0;
}
int rankq(Row q,int d){
 int n=1<<d;
 for(int b=1;b<n;b*=2)for(int y=0;y<n;y++)if(y&b)q[y]^=q[y^b];
 for(int y=0;y<n;y++)if(popcount(unsigned(y))>2&&q[y])return -1;
 array<int,7> e{};int r=0;
 for(int i=0;i<d;i++){
  int v=0;for(int j=0;j<d;j++)if(i!=j)v|=q[(1<<i)|(1<<j)]<<j;
  while(v){int j=countr_zero(unsigned(v));if(e[j])v^=e[j];else{e[j]=v;++r;break;}}
 }
 return r;
}
int main(int argc,char**argv){
 assert(argc==2);
 int k=atoi(argv[1]);assert(k==16||k==18);
 array<int,64> F{},A{};
 char buf[8];assert(scanf("%7s",buf)==1);
 for(int& x:F)assert(scanf("%d",&x)==1);
 for(int& x:A)assert(scanf("%d",&x)==1);
 vector<int>P;for(int y=0;y<64;y++)if(A[y]==26)P.push_back(y);else assert(A[y]==-6);
 assert(P.size()==8&&F[0]==-1);
 array<int,64> by{};
 for(int v=1;v<256;v++)if(popcount(unsigned(v))==1||popcount(unsigned(v))==3){
  int y=0;for(int i=0;i<8;i++)if(v>>i&1)y^=P[i];
  assert(!by[y]);by[y]=v;
 }
 for(int b:by)assert(b);
 int home[8][8]{};
 for(int x=1;x<64;x++)if(F[x]){
  int v=0;for(int i=0;i<8;i++)if(1-2*(popcount(unsigned(x&P[i]))%2)!=F[x])v|=1<<i;
  assert(popcount(unsigned(v))==2);
  int i=countr_zero(unsigned(v)),j=countr_zero(unsigned(v&(v-1)));
  assert(!home[i][j]);home[i][j]=x;
 }
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)assert(home[i][j]);
 array<int,8>D{},left{};
 D.fill(k==16?4:5);if(k==18)D[0]=D[1]=3;
 left=D;
 int e[8][8]{};
 long long graphs=0,quadratic=0;
 array<long long,7> byrank{};
 auto compute=[&]{
  ++graphs;
  Row q{};
  for(int y=0;y<64;y++){
   const int J=by[y];
   int c=0;
   for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if((J>>i&1)!=(J>>j&1))c+=e[i][j];
   int v=sg(A[y]-3*(k-2*c));assert(v);
   q[y]=v<0;
  }
  int r=rankq(q,6);
  if(r<0)return;
  ++quadratic;++byrank[r];
  if(r<4)return;
  // Save exact projected fibre counts, sparse in spatial coordinates.
  printf("graph %d %d",k,r);
  for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(e[i][j])printf(" %d:%d",home[i][j],e[i][j]);
  puts("");
 };
 auto search=[&](auto self,int i,int j)->void{
  if(i==7){assert(left[7]==0);compute();return;}
  if(j==8){if(!left[i])self(self,i+1,i+2);return;}
  int lo=max(0,left[i]-2*(7-j)),hi=min({2,left[i],left[j]});
  for(int c=lo;c<=hi;c++){
   int a=e[i][j]=c;
   bool pass=true;
   for(int z=0;z<i;z++){
    int I=e[z][i]+e[z][j]+a;
    int C=D[z]+D[i]+D[j]-2*I;
    if(!sg(-6-3*(k-2*C))){pass=false;break;}
   }
   if(!pass)continue;
   left[i]-=c;left[j]-=c;
   if(left[j]<=2*(6-i))self(self,i,j+1);
   left[i]+=c;left[j]+=c;
  }
 };
 search(search,0,1);
 fprintf(stderr,"terminal %d graphs %lld quadratic %lld rank0 %lld rank2 %lld rank4 %lld rank6 %lld\n",
         k,graphs,quadratic,byrank[0],byrank[2],byrank[4],byrank[6]);
}
