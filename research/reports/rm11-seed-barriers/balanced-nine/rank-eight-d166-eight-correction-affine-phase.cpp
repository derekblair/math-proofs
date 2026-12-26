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
int main(){
 for(int dep:{0,4,6}){
  array<int,8>X{0,1,2,4,8,16,32,dep==0?64:(1<<(dep-2))-1};
  // Dependence on the extra point, the first (dep-2) axes, and zero.
  int circuit=dep?128|((1<<(dep-1))-1):0;
  int tr=0;for(int x:X)tr^=x;
  assert(tr);
  for(int signs=0;signs<=(dep?1:0);signs++){
   int qc=0, bents=0, bases=0, exact=0;
   for(int aff=0;aff<256;aff++){
    Row q{};int lowest=-1;
    for(int y=0;y<128;y++){
     int n=0;
     for(int j=0;j<8;j++)n+=(chi(X[j],y)*(j==7?1-2*signs:1)<0);
     if(!(n&1)&&lowest<0)lowest=y;
     q[y]=((n>>1)&1)^(!(n&1)&&(chi(aff,y|128)<0));
    }
    assert(lowest>=0);
    ++bases;
    if(rankq(q)!=6)continue;
    ++qc;
    for(int&v:q)v=1-2*v;
    H(q);
    for(int y=0;y<128;y++)if(!q[y]!=!q[0])for(int f:{1,-1}){
     ++bents;
     unsigned both=0,one=0;bool ok=true;
     for(int j=0;j<8;j++){
      int x=X[j],s=j==7?1-2*signs:1;
      bool p=q[x]+f*q[x^y]==16*s,n=q[x]-f*q[x^y]==16*s;
      if(dep?!p&&!n:!p){ok=false;break;}
      if(p&&n)both|=1u<<j;else if(n)one|=1u<<j;
     }
     if(ok&&(!dep||(both&circuit)||(popcount(one&circuit)&1)))++exact;
    }
   }
   assert(bases==256&&qc==(dep?192:256)&&bents==128*qc&&exact==0);
   printf("dep %d sign %d bases %d phases %d bent extensions %d surviving %d\n",dep,signs,bases,qc,bents,exact);
  }
 }
}
