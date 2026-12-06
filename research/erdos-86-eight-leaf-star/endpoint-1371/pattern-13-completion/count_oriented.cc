#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using I=__uint128_t;
int pop(I a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
int bitnum(I a){return (uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64)));}
uint64_t cnt(I r,int k,const vector<I>& OK){
 if(k==0)return 1;
 uint64_t ans=0;
 while(pop(r)>=k){int b=bitnum(r);r^=I(1)<<b;ans+=cnt(r&OK[b],k-1,OK);}
 return ans;
}
int main(){
 for(int m:{0,1}){
  vector<int> fixed={1,2,4,8},V;
  if(m)fixed.push_back(7);
  set<int> skip={7,11,13,14,16,32,64,128},covered;
  for(int x:fixed)for(int j=0;j<8;j++)covered.insert(x^(1<<j));
  for(int x=0;x<256;x++)if(popcount((unsigned)x)%2&&!skip.count(x)&&find(fixed.begin(),fixed.end(),x)==fixed.end()){
   bool ok=true;for(int j=0;j<8;j++)if(covered.count(x^(1<<j)))ok=false;
   if(ok)V.push_back(x);
  }
  vector<I> OK(V.size());
  for(int a=0;a<int(V.size());a++)for(int b=0;b<int(V.size());b++)
   if(popcount((unsigned)(V[a]^V[b]))>=4)OK[a]|=I(1)<<b;
  uint64_t total=0;int shapes=0;
  for(int a=0;a<int(V.size());a++)for(int b=a+1;b<int(V.size());b++)for(int c=b+1;c<int(V.size());c++){
   int tri[3]={a,b,c},g[3]={};
   for(int j=0;j<3;j++)for(int k=j+1;k<3;k++)if(popcount((unsigned)(V[tri[j]]^V[tri[k]]))==2){g[j]++;g[k]++;}
   if(g[0]&&g[1]&&g[2]){total+=cnt(OK[a]&OK[b]&OK[c],11-fixed.size(),OK);shapes++;}
   for(int d=c+1;d<int(V.size());d++){
    int quad[4]={a,b,c,d}, h[4]={g[0],g[1],g[2],0},ed=(g[0]+g[1]+g[2])/2;
    for(int j=0;j<3;j++)if(popcount((unsigned)(V[quad[j]]^V[d]))==2){h[j]++;h[3]++;ed++;}
    if(!*min_element(h,h+4))continue;
    if(ed==6){
     bool allshare=false;
     for(int j=0;j<8;j++){
      int x=V[a]^(1<<j);
      if(popcount((unsigned)(x^V[b]))==1 && popcount((unsigned)(x^V[c]))==1 && popcount((unsigned)(x^V[d]))==1)allshare=true;
     }
     if(allshare)continue;
    }else if(ed!=2)continue;
    total+=cnt(OK[a]&OK[b]&OK[c]&OK[d],10-fixed.size(),OK);shapes++;
   }
  }
  cout<<m<<" oriented supports "<<total<<" clusters "<<shapes<<" candidates "<<V.size()<<endl;
 }
}
