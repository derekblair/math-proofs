#include <array>
#include <bit>
#include <cstdio>
#include <cassert>
#include <vector>
#include <algorithm>
using namespace std;
using Row=array<int,128>;
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
int main(){
 vector<Row> quot;
 for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b){
  Row q{};int j=0;
  for(int x=0;x<128;x++){
   int y=min({x,x^a,x^b,x^a^b});
   q[x]=x==y?j++:q[y];
  }
  assert(j==32);
  quot.push_back(q);
 }
 assert(quot.size()==2667);
 int x[6],sg[6],k,forms=0;
 long long hist[33]={};
 int mins[33]={};
 while(scanf("%d",&x[0])==1){
  for(int i=1;i<6;i++)if(scanf("%d",&x[i])!=1)return 1;
  for(int i=0;i<6;i++)if(scanf("%d",&sg[i])!=1)return 1;
  if(scanf("%d",&k)!=1)return 1;
  if(k)continue;
  Row a{};a[0]=1;for(int j=0;j<7;j++)a[1<<j]=1;
  for(int j=0;j<6;j++)a[x[j]]=sg[j];
  H(a);vector<int>S;
  for(int x=0;x<128;x++)if(a[x]%3==0)S.push_back(x);
  if(S.size()!=52)continue;
  ++forms;int m=32;
  for(auto&q:quot){
   unsigned t=0;for(int x:S)t|=1u<<q[x];
   int n=popcount(t);++hist[n];m=min(m,n);
  }
  ++mins[m];
 }
 printf("forms=%d\n",forms);
 for(int i=0;i<=32;i++)if(hist[i])printf("cosets=%d pairs=%lld minforms=%d\n",i,hist[i],mins[i]);
}
