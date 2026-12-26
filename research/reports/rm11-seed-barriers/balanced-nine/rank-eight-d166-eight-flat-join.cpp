#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using V=array<int,128>;
int c(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
V H(V a){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],z=a[x|d];a[x]=b+z;a[x|d]=b-z;}
 return a;
}
int add(int (&rows)[7],int a){
 for(int i=6;i>=0;i--)if(a>>i&1){if(rows[i])a^=rows[i];else{rows[i]=a;return 1;}}
 return 0;
}
int polarRank(V a){
 for(int i=1;i<128;i*=2)for(int x=0;x<128;x++)if(x&i)a[x]^=a[x^i];
 for(unsigned x=0;x<128;x++)if(a[x]&&popcount(x)>2)return -1;
 int rows[7]={},r=0;
 for(int i=0;i<7;i++){int y=0;for(int j=0;j<7;j++)if(i!=j)y|=a[(1<<i)^(1<<j)]<<j;r+=add(rows,y);}
 return r;
}
using F=array<int,8>;
vector<F> flats;
void init(){
 for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b)
 for(int c=b+1;c<128;c++)if((a^c)>c&&(b^c)>c&&(a^b^c)>c){
  F f{0,a,b,a^b,c,a^c,b^c,a^b^c};
  for(int x=0;x<128;x++){
   bool least=true;for(int v:f)if((v^x)<x){least=false;break;}
   if(!least)continue;
   F g=f;for(int&y:g)y^=x;flats.push_back(g);
  }
 }
 assert(flats.size()==188976);
}
bool allow(int p){return p==12||p==-4||p==-20||p==-36;}
int main(){
 init();
 for(int s:{8,9}){
 long long candidates=0,peaks=0,scalar=0,quadratic=0,bent=0;
 for(int w=(s==8?0:2);w<=(s==8?0:7);w++)for(int sg:{1,-1}){
  if(s==8&&sg==-1)continue;
  V a{};
  for(int x=0;x<128;x++){int z=8-2*popcount(unsigned(x))+(s==8?0:sg*c((1<<w)-1,x));a[x]=(z%3+4)%3-1;}
  int xorA=0;for(int x=0;x<128;x++)if(a[x])xorA^=x;
  V A=H(a),ord{};for(int y=0;y<128;y++)ord[y]=y;
  sort(ord.begin(),ord.end(),[&](int x,int y){return abs(A[x])>abs(A[y]);});
  bool pk[128][17]={};
  for(int y=0;y<128;y++)for(int t=-8;t<=8;t++)pk[y][t+8]=allow(2*A[y]-6*t)||allow(-2*A[y]+6*t);
  for(const F&f:flats){
   unsigned present=0;for(int i=0;i<8;i++)if(a[f[i]])present|=1<<i;
   if(popcount(present)<(s==8?7:6))continue;
   for(unsigned mask=present;mask;mask=(mask-1)&present){
    int k=popcount(mask);if(s==8?k!=7:k<6)continue;
    int sx=0;for(int i=0;i<8;i++)if(mask>>i&1)sx^=f[i];if(sx!=xorA)continue;
    ++candidates;
    V q{};bool good=true;
    for(int j=0;j<128;j++){
      int y=ord[j],t=0;
      for(int i=0;i<8;i++)if(mask>>i&1)t+=a[f[i]]*c(f[i],y);
      if(!pk[y][t+8]){good=false;break;}
      q[y]=!allow(2*A[y]-6*t);
      if(j==7)++peaks;
    }
    if(!good)continue;
    ++scalar;
    if(polarRank(q)!=6)continue;
    ++quadratic;
    for(int&x:q)x=1-2*x;
    V W=H(q);
    for(int l=0;l<128;l++)if(!W[l]!=!W[0])for(int z:{1,-1}){
     bool good=true;for(int i=0;i<8;i++)if(mask>>i&1)
       if(W[f[i]]+z*W[f[i]^l]!=16*a[f[i]]){good=false;break;}
     bent+=good;
    }
   }
  }
 }
 assert(candidates==(s==8?560:57186)&&peaks==0&&scalar==0&&quadratic==0&&bent==0);
 printf("s=%d candidates=%lld peaks=%lld scalar=%lld quadratic=%lld bent=%lld\n",s,candidates,peaks,scalar,quadratic,bent);
 }
}
