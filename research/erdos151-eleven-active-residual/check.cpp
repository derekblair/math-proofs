#include <array>
#include <bit>
#include <iostream>
#include <string>
using namespace std;
int n;
unsigned A[16];
int color[16];
bool four(int left,int used=0) {
 if(!left)return true;
 int v=-1,best=-1; unsigned vs=0;
 for(int i=0;i<n;i++)if(color[i]<0){
  unsigned seen=0;
  for(auto z=A[i];z;z&=z-1){int j=countr_zero(z);if(color[j]>=0)seen|=1u<<color[j];}
  int k=32*popcount(seen)+popcount(A[i]);
  if(k>best){best=k;v=i;vs=seen;}
 }
 for(int c=0;c<4&&c<=used;c++) if(!(vs>>c&1)){
  color[v]=c;
  if(four(left-1,max(used,c+1)))return true;
  color[v]=-1;
 }
 return false;
}
int main(){
 long long cnt=0,k4=0,bad=0;string s;
 while(cin>>s){++cnt;n=s[0]-63;A[0]=0;for(int i=1;i<n;i++)A[i]=0;
  int t=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,t++)
   if(((s[1+t/6]-63)>>(5-t%6))&1){A[i]|=1u<<j;A[j]|=1u<<i;}
  bool ok=true;
  for(int i=0;i<n&&ok;i++)for(auto p=A[i]>>(i+1)<<(i+1);p;p&=p-1){
    auto nb=A[i]&A[countr_zero(p)];for(auto z=nb;z;z&=z-1)if(A[countr_zero(z)]&nb){ok=false;break;}
  }
  if(!ok){k4++;continue;}
  for(int i=0;i<n;i++)color[i]=-1;
  if(!four(n)){++bad;cout<<"BAD "<<s<<"\n";}
 }
 cout<<"graphs "<<cnt<<" K4 "<<k4<<" non-four "<<bad<<"\n";
}
