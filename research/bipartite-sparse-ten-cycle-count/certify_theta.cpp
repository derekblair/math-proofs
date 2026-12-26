#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cstdlib>
using namespace std;
const int D=65536;
int T,r;
uint64_t nboxes=0;
using Box=array<int,6>;
int W(int a,int b,int c) {
 if(a<b)swap(a,b);if(b<c)swap(b,c);if(a<b)swap(a,b);
 if(1LL*c*(a+b)<=1LL*a*b)return a+b;
 __int128 s=1LL*a*b+1LL*a*c+1LL*b*c, d=4LL*a*b*c;
 return (s*s+d-1)/d;
}
const int C4=5900*16;
const int C6=6578*16, K23=6652*16;
int pathCost(const Box& L,const Box& H,initializer_list<int> lst){
 int d[5],sz=0;for(int i:lst)d[sz++]=i;
 int P[5][5];for(int i=0;i+1<sz;i++)P[i][i+1]=D;
 for(int l=2;l<sz;l++)for(int i=0;i+l<sz;i++){
  int j=i+l,z=min(P[i][j-1]+H[d[j-1]],P[i+1][j]+H[d[i+1]]);
  for(int k=i+1;k<j;k++){int c=max(P[i][k],P[k][j]);if(c<z)
      z=min(z,max(c,W(D-L[d[i]],D-L[d[k]],D-L[d[j]])));}
  P[i][j]=z;
 }
 return P[0][sz-1];
}
int calc(const Box& L,const Box& H){
 // a,b,s,x,y,z: smaller/larger hubs, minimum short center, long interiors
 int a=L[0],b=L[1],s=L[2],x=L[3],y=L[4],z=L[5];
 int A=H[0],B=H[1],S=H[2],X=H[3],Y=H[4],Z=H[5];
 int res=min(2*D-b,D+(r==2?C4:K23)-max({x,y,z}));
 if(r==2)res=min(res,D+C6-s);
 if(res<=T)return res;
 int mid=min(D+Y,W(D-x,D-y,D-z));
 res=min({res,max(mid,D+S+A+B),
          max(D+S+A,pathCost(L,H,{3,4,5,1})),
          max(D+S+B,pathCost(L,H,{0,3,4,5}))});
 if(res<=T)return res;
 int sh=max(2*D-int((1LL*(D-a)*(D-b))/(2*D-a-b==0?1:2*D-a-b)),2*D-a-b);
 res=min(res,max(sh,pathCost(L,H,{0,3,4,5,1})));
 int tup=r*(D-s),sa=D+r*A,sb=D+r*B;
 res=min({res,max({sa,sb,mid,W(D-x,tup,D-z)}),
    max({sa,sb,min(sa+X,W(tup,D-x,D-y)),min(sb+Z,W(tup,D-z,D-y))}),
    max(sa,sb)+min({tup,D-x,D-y,D-z}),
    max(sb,sa+X+Y),max(sa,sb+Z+Y)});
 return res;
}
bool cover(Box L,Box H){
 H[0]=min(H[0],H[1]);L[1]=max(L[1],L[0]);
 if(L[0]>H[0]||L[1]>H[1])return true;
 nboxes++;
 int u=calc(L,H);
 if(u<=T)return true;
 int j=0;for(int i=1;i<6;i++)if(H[i]-L[i]>H[j]-L[j])j=i;
 int m=(H[j]+L[j])/2;
 if(m<=L[j]||m>=H[j]){
   cout<<"FAILED ";for(int i=0;i<6;i++)cout<<L[i]<<":"<<H[i]<<" ";cout<<u<<" "<<nboxes<<"\n";
   return false;
 }
 Box Lo=L,Hi=H;Lo[j]=Hi[j]=m;
 return cover(L,Hi)&&cover(Lo,H);
}
int main(int argc,char**argv){
 r=atoi(argv[1]);T=atoi(argv[2]);
 Box L{},H;H.fill(D);
 bool ok=cover(L,H);
 cout<<r<<" "<<T<<" "<<D<<" "<<nboxes<<" "<<ok<<"\n";return !ok;
}
