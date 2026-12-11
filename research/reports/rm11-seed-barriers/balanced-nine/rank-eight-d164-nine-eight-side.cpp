#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
bool pal(int a){return a==12||a==-4||a==-20||a==-36;}
using Row=array<int,128>;
using D=array<int,7>;
Row a{},A{};
D degN{},degP{};
vector<int> pp,pn,zero,chosen;
int k,np,n0;
long long slots,peaks,scalar,rank6,pins,budget,means,lift;
array<long long,129> hist;
array<int,128> signAt;
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
int qr(Row p){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)p[x]^=p[x^d];
 for(unsigned x=0;x<128;x++)if(popcount(x)>2&&p[x])return -1;
 int r=0,R[7]={};
 for(int i=0;i<7;i++){
  int x=0;for(int j=0;j<7;j++)if(j!=i)x|=p[(1<<i)^(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;r++;break;}}
 }
 return r;
}
void check(){
 ++slots;
 int xx=0;for(int x:chosen)xx^=x;
 if(xx)return;
 ++peaks;
 Row q{};
 for(int y=0;y<128;y++){
  int t=0;for(int x:chosen)t+=signAt[x]*chi(x,y);
  int z=2*A[y]-6*t;
  if(!pal(z)&&!pal(-z))return;
  q[y]=!pal(z);
 }
 ++scalar;
 if(qr(q)!=6)return;
 ++rank6;
 for(int& x:q)x=1-2*x;
 const Row sigma=q;
 H(q);
 for(int x:chosen){
  if(q[x]&&q[x]!=16*signAt[x])return;
  if(!a[x]&&!q[x])return;
 }
 ++pins;
 if(k==9){
  int up=0;
  for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
  for(int x:chosen)if(!q[x])--up;
  ++hist[up+64];
  if(up<26)return;
 }
 ++budget;
 if(k==9){
  bool any=false;
  for(int j=0;j<128;j++)if(!q[j]!=!q[0]){
   Row first{};
   for(int x=0;x<128;x++)if(!q[x]&&!a[x])first[x]=q[x^j]/16;
   for(int x:chosen)if(!q[x])first[x]=-q[x^j]/16;
   H(first);
   bool ok=true;
   for(int y=0;y<128;y++){
    int m=first[y]*sigma[y]*chi(j,y);
    if(m>6||m< -18||(6-m)%4){ok=false;break;}
   }
   means+=ok;any|=ok;
  }
  if(!any)return;
 }
 for(int j=0;j<128;j++)if(!q[j]!=!q[0])for(int t:{1,-1}){
  bool ok=true;
  for(int x:chosen){
   int W=q[x],Z=t*q[x^j],v=16*signAt[x];
   if(!a[x]?(W+Z!=v||W-Z!=v):(W+Z!=v&&W-Z!=v)){ok=false;break;}
  }
  lift+=ok;
 }
}
void positive(int i,int todo){
 D cap{},lo{};
 int total=0, req=0;
 for(int u=0;u<7;u++){
  cap[u]=(k-3)/2-degP[u]-n0+degN[u];
  lo[u]=max(0,cap[u]-2);
  if(cap[u]<0||lo[u]>todo)return;
  total+=cap[u];req+=lo[u];
 }
 if(total<2*todo||req>3*todo)return;
 if(!todo){for(int u=0;u<7;u++)if(cap[u]&&cap[u]!=2)return;check();return;}
 for(int j=i;j+todo<=int(pp.size());j++){
  int x=pp[j];bool ok=true;
  for(int u=0;u<7;u++)if((x>>u&1)&&!cap[u]){ok=false;break;}
  if(!ok)continue;
  for(int u=0;u<7;u++)degP[u]+=x>>u&1;
  chosen.push_back(x);signAt[x]=a[x];
  positive(j+1,todo-1);
  chosen.pop_back();
  for(int u=0;u<7;u++)degP[u]-=x>>u&1;
 }
}
void negative(int i,int todo,int npos){
 if(!todo){
  if(k==9){
   auto perm=chosen;
   bool good=false;
   do {
    int prev=-1;
    bool keep=true;
    for(int u=0;u<7;u++){
     int col=0;
     for(int x:perm)col=(col<<1)|(x>>u&1);
     if(col<prev){keep=false;break;}
     prev=col;
    }
    good|=keep;
   } while(!good&&next_permutation(perm.begin(),perm.end()));
   if(!good)return;
  }
  positive(0,npos);return;
 }
 for(int j=i;j+todo<=int(pn.size());j++){
  int x=pn[j];
  for(int u=0;u<7;u++)degN[u]+=x>>u&1;
  chosen.push_back(x);signAt[x]=a[x];
  negative(j+1,todo-1,npos);
  chosen.pop_back();
  for(int u=0;u<7;u++)degN[u]-=x>>u&1;
 }
}
void paired(int i,int todo,int usedN,int usedP){
 if(usedN>n0||usedP>k-n0)return;
 if(!todo){negative(0,n0-usedN,k-n0-usedP);return;}
 for(int j=i;j+todo<=int(zero.size());j++){
  int x=zero[j];
  for(int psi:{1,-1}){
   D& d=(psi==1?degP:degN);
   for(int u=0;u<7;u++)d[u]+=x>>u&1;
   chosen.push_back(x);signAt[x]=psi*chi(x,127);
   paired(j+1,todo-1,usedN+(psi<0),usedP+(psi>0));
   chosen.pop_back();
   for(int u=0;u<7;u++)d[u]-=x>>u&1;
  }
 }
}
int main(){
 for(int x=0;x<128;x++){
  int z=8-2*popcount(unsigned(x));
  a[x]=A[x]=(z%3+4)%3-1;
  int s=a[x]*chi(x,127);
  if(s==1)pp.push_back(x);
  else if(s==-1)pn.push_back(x);
  else zero.push_back(x);
 }
 H(A);
 for(auto [m,p]:vector<pair<int,int>>{{7,2},{9,0}}){
  k=m;np=p;
  for(n0=(m==7?0:1);n0<=(m==7?2:3);n0+=2){
   slots=peaks=scalar=rank6=pins=budget=means=lift=0;hist.fill(0);
   paired(0,np,0,0);
   printf("k=%d paired=%d n0=%d caps=%lld xor=%lld scalar=%lld rank=%lld pins=%lld budget=%lld means=%lld lifts=%lld\n", k,np,n0,slots,peaks,scalar,rank6,pins,budget,means,lift);
   for(int i=0;i<129;i++)if(hist[i])printf("upper=%d count=%lld\n",i-64,hist[i]);
   fflush(stdout);
  }
 }
}
