#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using R=array<int,128>;
int parity(int x){return popcount(unsigned(x))&1;}
void H(R& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){
 int v=a[x],w=a[x|d];a[x]=v+w;a[x|d]=v-w;
}}
int pal(int x){return x==12||x==-4||x==-20||x==-36;}
bool anypal(int x){return pal(x)||pal(-x);}
int dist(const vector<int>& a,int y,int k){
 if(!y)return 0;
 array<int,256> q{};array<unsigned char,256> d{};d.fill(255);
 int head=0,tail=1;d[0]=0;
 while(head<tail){
  int x=q[head++],n=d[x]+1;if(n>k)break;
  for(int t:a){
   int z=x^(128+t);if(z==y)return n;
   if(d[z]==255){d[z]=n;q[tail++]=z;}
  }
 }
 return 255;
}
int score(int k,const R& a){
 R A=a;H(A);int xr=0;for(int x=0;x<128;x++)if(a[x])xr^=x;
 set<array<int,7>> Bs;
 for(int b=0;b<2;b++){
  R q{};bool ok=true;
  for(int y=0;y<128;y++){
   int j=b^parity(xr&y),z=2*A[y]-6*(k-2*j);bool allowed=false;
   for(int t=j;t<=k;t+=2)allowed|=anypal(2*A[y]-6*(k-2*t));
   if(!allowed){ok=false;break;}
   q[y]=(z&15)==4;
  }
  if(!ok)continue;
  for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)q[x]^=q[x^d];
  for(int x=0;x<128;x++)if(popcount(unsigned(x))>2&&q[x])ok=false;
  if(!ok)continue;
  array<int,7>B{};for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j)B[i]|=q[(1<<i)^(1<<j)]<<j;
  Bs.insert(B);
 }
 int best=-127;
 for(int r=1;r<128;r++){
  array<vector<int>,2> sides;
  for(int x=0;x<128;x++)if(a[x])sides[parity(x&r)].push_back(x);
  int e=parity(xr&r);
  for(const auto& B:Bs){
   int v=e?xr:0;
   for(int i=0;i<7;i++)v^=parity(B[i]&r)<<i;
   assert(parity(v&r)==e);
   for(int side=0;side<2;side++){
    int bound=64-sides[side].size();if(bound<=best)continue;
    int rhs=side?v:v^xr, par=e^(side?0:(k&1));
    int d=dist(sides[side],rhs+128*par,min(k,bound-best-1));
    if(d<=k)best=max(best,bound-d);
   }
  }
 }
 return best;
}
int floor4(int x){return x>=0?x/4:-((-x+3)/4);}
int main(int argc,char**argv){
 assert(argc==2);int T=stoi(argv[1]);int s=0,r=0,w=0,k=0,b=0;
 string tag;set<tuple<int,int,int,vector<int>,vector<int>>> done;
 while(cin>>s>>r>>w>>k>>tag){
  assert(r==7&&tag=="full"&&s>=9&&s<=14&&0<=k&&k<=T);
  vector<int>E(s-8),S(s-8);for(int&v:E)cin>>v;for(int&v:S)cin>>v;cin>>b;assert(cin&&0<=b&&b<=1);
  if(!done.emplace(s,k,w,E,S).second)continue;
  R a{};for(int x:{0,1,2,4,8,16,32,64})a[x]=1;
  for(int i=0;i<s-8;i++){assert(0<E[i]&&E[i]<128&&!a[E[i]]&&(S[i]==1||S[i]==-1));a[E[i]]=S[i];}
  H(a);for(int&x:a)x=(1-x+129)%3-1;
  assert(count_if(a.begin(),a.end(),[](int x){return x!=0;})==w);
  int diff=w-(60+3*T-s);assert(diff%3==0);
  int need=2*k+2*diff/3, upper=score(k,a);
  cout<<s<<' '<<k<<' '<<w;for(int v:E)cout<<' '<<v;for(int v:S)cout<<' '<<v;
  cout<<" need "<<need<<" upper "<<upper<<" pair-cap "<<min(T-k,floor4(upper-need))<<'\n';
 }
}
