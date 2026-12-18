#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I=long long;
struct Shelf {
 int n,lo,sz,pairBudget,firstUnpaired;
 I constrained=0; int counts[37]{}, minTop[37], minCombined[37]; int minRemaining=INT_MAX,minPenultimate=INT_MAX,minLast=INT_MAX;
 I choose[41][41]{};
 I M[21][21]{};
 int x[20]{},e[20]{};
 I passed[21]{};
 int lowCombined=INT_MAX,lowSingle=INT_MAX;
 array<int,21> witness{};
 int top;
 I C(int n,int k)const{return k>=0&&k<=n?choose[n][k]:0;}
 I K(int j,int a)const{
  I v=0;for(int h=0;h<=j;h++)v+=(h%2?-1:1)*C(a,h)*C(n-a,j-h);return v;
 }
 void rec(int i,int left,int rem){
  if(i==sz-2){
   if(rem%e[i])return;
   int a=rem/e[i];
   if(a>left)return;
   x[i]=a;x[i+1]=left-a;
   ++passed[0];
   for(int j=1;j<=n/2;j++){
    I c=M[j][sz];for(int k=0;k<sz;k++)c+=M[j][k]*x[k];
    if(c<0||c%512)return;
    ++passed[j];
   }
   int forced=0;
   for(int k=0;k<sz&&lo+k<firstUnpaired;k++)forced+=x[k];
   if(forced>pairBudget)return;
   ++constrained;
   assert(forced<=36);
   ++counts[forced];
   minTop[forced]=min(minTop[forced],x[top-lo]);
   int agg=0;
   for(int k=0;k<=top-lo;k++) agg+=x[k];
   minCombined[forced]=min(minCombined[forced],agg);
   int cost=0;for(int k=0;k<sz;k++)if(lo+k<=top)cost+=x[k];
   minRemaining=min(minRemaining,cost-pairBudget);
   if(top>firstUnpaired)minPenultimate=min(minPenultimate,x[top-lo-1]+forced-pairBudget);
   minLast=min(minLast,x[top-lo]+forced-pairBudget);
   if(cost<lowCombined){lowCombined=cost;copy(x,x+sz,witness.begin());}
   if(top>=lo&&top<=n/2)lowSingle=min(lowSingle,x[top-lo]);
   return;
  }
  for(int a=0;a<=min(left,rem/e[i]);a++){x[i]=a;rec(i+1,left-a,rem-a*e[i]);}
 }
 void run(){
  sz=n/2-lo+1;assert(sz>=2&&sz<20);
  for(int a=0;a<=n;a++){
   choose[a][0]=1;
   for(int j=1;j<=a;j++)choose[a][j]=choose[a-1][j-1]+choose[a-1][j];
  }
  for(int i=0;i<sz;i++){int v=n-2*(lo+i);e[i]=v*v-1;}
  for(int k=0;k<=n/2;k++){
   int j=2*k;M[k][sz]=K(j,0)+K(j,n);
   for(int i=0;i<sz;i++)M[k][i]=K(j,lo+i)+K(j,n-lo-i);
  }
  fill(minTop,minTop+37,INT_MAX);
  fill(minCombined,minCombined+37,INT_MAX);
  rec(0,255,256*n-n*n-255);
  printf("n=%d min-short=%d threshold=%d",n,lo,top);
  for(int j=0;j<=n/2;j++)printf(" %d:%lld",2*j,passed[j]);
  if(lowCombined!=INT_MAX){
   printf(" constrained=%lld combined-min=%d single-min=%d unpaired-min=%d individual-previous-min=%d individual-top-min=%d sample=",constrained,lowCombined,lowSingle,minRemaining,minPenultimate,minLast);
   for(int i=0;i<sz;i++)printf("%s%d",i?",":"",witness[i]);
  }
  puts("");
  for(int i=0;i<37;i++) if(counts[i])
   printf("forced=%d count=%d minTop=%d minCombined=%d\n",i,counts[i],minTop[i],minCombined[i]);
 }
};
int main(int argc,char**argv){
 assert(argc==6);Shelf s;s.n=atoi(argv[1]);s.lo=atoi(argv[2]);s.top=atoi(argv[3]);s.pairBudget=atoi(argv[4]);s.firstUnpaired=atoi(argv[5]);assert(s.lo<=s.firstUnpaired&&s.firstUnpaired<=s.top&&s.top<=s.n/2);
 assert(s.n%2&&s.n<=39&&s.lo>=1);s.run();
}
