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
#include <map>
#include <vector>
int r;
array<int,10>X;
long long shape,signsunder,phases,matched;
map<vector<int>,long long> survivor;
void test(){
 int previous=-1;
 for(int y=r-1;y>=0;y--){
  int value=0;
  for(int j=r+1;j<10;j++)value=2*value+(X[j]>>y&1);
  if(value<previous)return;
  previous=value;
 }
 int tr=0;for(int x:X)tr^=x;
 if(!tr)return;
 ++shape;
 vector<int> deps;
 for(unsigned code=1;code<1024;code++)if(!(popcount(code)&1)){
  int t=0;for(int j=0;j<10;j++)if(code>>j&1)t^=X[j];
  if(!t)deps.push_back(popcount(code));
 }
 sort(deps.begin(),deps.end());
 for(int signs=0;signs<(1<<(9-r));signs++){
   ++signsunder;
   Row n{};
   for(int y=0;y<128;y++)for(int j=0;j<10;j++)
     n[y]+=chi(X[j],y)*(j<=r?1:1-2*((signs>>(j-r-1))&1))<0;
   for(int aff=0;aff<256;aff++){
    Row q{};
    for(int y=0;y<128;y++)q[y]=1^((n[y]>>1)&1)^((n[y]&1)&&(chi(aff,y|128)<0));
    if(rankq(q)!=6)continue;
    ++phases;
    for(int&v:q)v=1-2*v;
    H(q);
    bool ok=true;
    for(int j=0;j<10;j++)
     if(q[X[j]]&&q[X[j]]!=16*(j<=r?1:1-2*((signs>>(j-r-1))&1))){ok=false;break;}
    if(ok){++matched;++survivor[deps];}
   }
 }
}
void sets(int i,int lo){
 if(i==10){test();return;}
 for(int x=lo;x<(1<<r);x++)if(popcount(unsigned(x))>=2){X[i]=x;sets(i+1,x+1);}
}
int main(){
 for(r=3;r<=7;r++){
  shape=signsunder=phases=matched=0;survivor.clear();
  X[0]=0;for(int j=0;j<r;j++)X[j+1]=1<<j;
  sets(r+1,3);
  const long long expectedForms[]={0,0,0,0,120,805,397,56};
  const long long expectedPhases[]={0,0,0,0,0,998400,519168,49408};
  const long long expectedPins[]={0,0,0,0,0,0,5504,140};
  assert(shape==expectedForms[r]&&phases==expectedPhases[r]&&matched==expectedPins[r]);
  printf("rank %d normal forms %lld signed %lld phases %lld match %lld\n",r,shape,signsunder,phases,matched);
  for(auto&[ds,n]:survivor){for(int j:ds)printf("%d ",j);printf(": %lld\n",n);}
 }
}
