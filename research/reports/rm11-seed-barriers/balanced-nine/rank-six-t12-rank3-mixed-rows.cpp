#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using R=array<int,32>;
using V=array<int,64>;
int sign(int a,int b){return 1-2*(popcount(unsigned(a&b))&1);}
void fw(R &a){for(int d=1;d<32;d*=2)for(int i=0;i<32;i++)if(!(i&d)){int x=a[i],y=a[i|d];a[i]=x+y;a[i|d]=x-y;}}
int r3(int x){return (x+49)%3-1;}
int main(){
 set<V> roots;
 for(V a;cin>>a[0];){
  for(int i=1;i<64;i++)cin>>a[i];
  int o=-1;for(int i=0;i<8;i++)if((a[8*i]+8)%3)o=i;
  assert(o>=0);
  int p=0;
  for(int b=1;b<8;b++){
   bool ok=true;
   for(int x=1;x<8;x++)for(int j=0;j<8;j++){
    int y=a[8*(x^o)+j];
    if(sign(b,x)==1?y!=-8:(y!=-14&&y!=-2))ok=false;
   }
   if(ok){assert(!p);p=b;}
  }
  if(!p)continue;
  vector<int>C,H;
  for(int x=0;x<8;x++)(sign(p,x)==1?C:H).push_back(x);
  assert(C.size()==4&&H.size()==4&&C[0]==0&&C[3]==(C[1]^C[2]));
  // Both sorted lists form parallel affine copies of the same two-space.
  for(int i=0;i<4;i++)assert((C[i]^H[i])==H[0]);
  V y{};for(int i=0;i<4;i++)for(int j=0;j<8;j++){y[8*i+j]=a[8*(o^C[i])+j];y[32+8*i+j]=a[8*(o^H[i])+j];}
  roots.insert(y);
 }
 assert(roots.size()==2);
 array<R,128>K{};
 for(int s=0;s<128;s++)for(int x=0;x<32;x++){
  int n=1; for(int a=1;a<8;a++)n+=sign(a,x)*(1-2*(s>>(a-1)&1)); K[s][x]=r3(n);
 }
 for(auto Y:roots){
  vector<int>L; for(int j=0;j<32;j++)if(Y[32+j]==-2)L.push_back(j);
  assert(L.size()==24);
  set<V> out;
  uint64_t candidates=0;
  for(int i=0;i<24;i++)for(int j=i+1;j<24;j++)for(int l=j+1;l<24;l++)for(int h=l+1;h<24;h++){
   array<int,4>A{L[i],L[j],L[l],L[h]};
   for(int s=0;s<8;s++){
    R G{}; for(int x=0;x<32;x++){int n=sign(A[0],x);for(int j=1;j<4;j++)n+=sign(A[j],x)*(1-2*(s>>(j-1)&1));G[x]=r3(n);}
    for(auto B:K){
     R g{},k{};
     for(int x=0;x<32;x++){
      g[x]=B[x]?G[x]:-2*G[x];
      k[x]=G[x]?B[x]:-2*B[x];
     }
     fw(g);
     bool ok=true;
     for(int x=0;x<32&&ok;x++){
      int m=abs(g[x]);
      if(find(A.begin(),A.end(),x)!=A.end())ok=m==4||m==8;
      else if(Y[32+x]==-2)ok=m==0||m==12;
      else ok=m==0;
     }
     candidates++;
     if(!ok)continue;
     fw(k);
     V v{};
     for(int x=0;x<32&&ok;x++){
      int m=abs(k[x]);
      if(x>=8)ok=m==6;
      else if(Y[x]==-12)ok=m==2;
      else {assert(Y[x]==-4);ok=m==2||m==10;}
      v[x]=m;v[32+x]=abs(g[x]);
     }
     if(ok)out.insert(v);
    }
   }
  }
  assert(candidates==10881024&&out.empty());
  cout<<candidates<<" candidates, zero rows\n";
 }
}
