#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
using U=unsigned;
int main(){
 unsigned graphs=0,tt=0,records=0;
 for(unsigned g=0;g<(1u<<15);++g){
  unsigned a[6]{},f[6]{};int b=0;bool ok=1;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,b++)if(g>>b&1)a[i]|=1u<<j,a[j]|=1u<<i;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(a[i]>>j&1){
   unsigned x=a[i]&a[j];if(!x)f[i]|=1u<<j,f[j]|=1u<<i;
   for(int k=0;k<6;k++)if((x>>k&1)&&(x&a[k]))ok=0;
  }
  if(!ok)continue;++graphs;
  unsigned t[20]{},q=0,deg[6]{},triCount[20]{},vCount[6]{};
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)
   if((a[i]>>j&1)&&(a[i]>>k&1)&&(a[j]>>k&1))t[q++]=(1u<<i)|(1u<<j)|(1u<<k);
  tt+=q;
  for(int i=0;i<6;i++)deg[i]=1+std::popcount(f[i]);
  std::array<int,6> p{0,1,2,3,4,5};unsigned num=0;
  do{
   U sel=0,seen=0;
   for(int u:p){if(!(seen&f[u]))sel|=1u<<u;seen|=1u<<u;}
   for(int i=0;i<6;i++)if(sel>>i&1){assert(!(sel&f[i]));++vCount[i];}
   for(unsigned j=0;j<q;j++)if((sel&t[j])==t[j])++triCount[j];
   num+=std::popcount(sel);
  }while(std::next_permutation(p.begin(),p.end()));
  int boundNumerator=num; unsigned ind=0;
  for(int i=0;i<6;i++)assert(vCount[i]*deg[i]==720);
  for(unsigned j=0;j<q;j++){
   unsigned prod=1;for(int i=0;i<6;i++)if(t[j]>>i&1)prod*=deg[i];
   assert(triCount[j]*prod==720);boundNumerator-=triCount[j];
  }
  for(U X=0;X<64;X++){
   bool valid=true;for(int i=0;i<6;i++)if((X>>i&1)&&(X&f[i]))valid=false;
   for(unsigned j=0;j<q;j++)if((X&t[j])==t[j])valid=false;
   if(valid)ind=std::max(ind,unsigned(std::popcount(X)));
  }
  assert(int(ind)*720>=boundNumerator);records+=int(ind)*720==boundNumerator;
 }
 printf("K4-free labelled order-six graphs: %u, triangles across graphs: %u, exact expectation equality: %u\n",graphs,tt,records);
}
