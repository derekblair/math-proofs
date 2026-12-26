#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <functional>
#include <set>
using namespace std;
using U=__uint128_t;
using Row=array<int,128>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
int pc(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int tz(U x){assert(x);return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
struct Split{vector<U> bins;vector<int> per;};
array<vector<Split>,7> P;
vector<int> piv;
void gen(int r,int from,U space){
 if(int(piv.size())==r){
  Split t;t.bins.resize(1<<r);
  for(int x=0;x<128;x++){
   int y=0;for(int i=0;i<r;i++)if(chi(x,piv[i])<0)y|=1<<i;
   t.bins[y]|=U(1)<<x;
   if(!y&&x)t.per.push_back(x);
  }
  P[r].push_back(move(t));return;
 }
 for(int x=from;x<128;x++){
  if(space>>x&1)continue;
  int ix=31-countl_zero(unsigned(x));
  if(!piv.empty()&&ix<=31-countl_zero(unsigned(piv.back())))continue;
  bool ok=true;
  for(int y:piv)if(x>>(31-countl_zero(unsigned(y)))&1)ok=false;
  if(!ok)continue;
  U t=space;
  for(int y=0;y<128;y++)if(space>>y&1)t|=U(1)<<(x^y);
  piv.push_back(x);gen(r,x+1,t);piv.pop_back();
 }
}
struct Target{int r,u,p;};
vector<Target> W[8][129];
using Q=uint64_t;
using Key=array<unsigned char,65>;
array<array<Q,64>,7> signs;
array<array<set<Key>,129>,7> keys;
Key signature(int r,Q Z){
 Key h{};
 int n=1<<r,q=popcount(Z);
 for(int y=1;y<n;y++)++h[abs(q-2*popcount(Z&signs[r][y]))];
 return h;
}
bool costPattern(int r,int w,const Split& t,U Z,int need,int budget){
 vector<pair<int,int>> a;
 for(int i=0;i<size_t(1<<r);i++)a.emplace_back(pc(t.bins[i]&Z),i);
 sort(a.begin(),a.end());
 int n=a.size(),nodes=0;
 array<int,65> pref{};
 for(int i=0;i<n;i++)pref[i+1]=pref[i]+a[i].first;
 auto dfs=[&](auto&& self,int i,int left,int cost,Q mask)->bool{
  if(i+left>n||cost<0||pref[i+left]-pref[i]>cost)return false;
  if(!left)return keys[r][w].count(signature(r,mask));
  // A capped exploratory branch is retained, never excluded.
  if(++nodes>20000)return true;
  if(self(self,i+1,left-1,cost-a[i].first,mask|(Q(1)<<a[i].second)))return true;
  return self(self,i+1,left,cost,mask);
 };
 return dfs(dfs,0,need,budget,0);
}
bool possible(U Z,const Row& d,Target v){
 int r=v.r,sz=128>>r,q=v.u/sz;
 assert(v.u%sz==0&&q>0&&q<=(1<<r));
 int in=pc(Z)-v.p;
 if(in>v.u)return false;
 if(in<=0)return true;
 const int L=in/q,need=q*L*(L-1)/2+(in%q)*L;
 int maxd=*max_element(d.begin()+1,d.end());
 if((sz-1)*maxd<need)return false;
 for(const auto& t:P[r]){
  int sum=0;for(int x:t.per)sum+=d[x];
  if(sum<need)continue;
  array<int,65> cnt{};
  for(U b:t.bins)++cnt[pc(b&Z)];
  int to=(1<<r)-q,out=0;
  for(int c=0;to;c++){int t=min(to,cnt[c]);out+=t*c;to-=t;}
  if(out>v.p)continue;
  int h=r==6&&v.u==86?15:r==5&&v.u==84?10:r==4&&v.u==88?4:0;
  if(!h){if(costPattern(r,v.u,t,Z,(1<<r)-q,v.p))return true;else continue;}
  const int z=(1<<r)-q;assert(z==h+(r==6?6:1));
  array<int,64>a{};
  for(int i=0;i<(1<<r);i++)a[i]=pc(t.bins[i]&Z);
  for(int l=1;l<(1<<r);l++)for(int s:{0,1}){
   array<int,9>b{},c{};
   for(int i=0;i<(1<<r);i++)
    if(int(chi(i,l)<0)==s)++b[a[i]];else ++c[a[i]];
   int H=h,tot=0;
   for(int i=0;H;i++){int take=min(H,b[i]);tot+=take*i;H-=take;}
   for(int i=0,T=z-h;T;i++){int take=min(T,c[i]);tot+=take*i;T-=take;}
   if(tot<=v.p && costPattern(r,v.u,t,Z,(1<<r)-q,v.p))return true;
  }
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==4);
 for(int r=2;r<=6;r++)for(int y=0;y<(1<<r);y++)
  for(int x=0;x<(1<<r);x++)if(chi(x,y)<0)signs[r][y]|=Q(1)<<x;
 FILE* sf=fopen(argv[3],"r");assert(sf);
 int sr,sw;unsigned long long z;
 while(fscanf(sf,"%d%d%llu",&sr,&sw,&z)==3)keys[sr][sw].insert(signature(sr,z));
 fclose(sf);
 const int e=atoi(argv[1]);
 assert(e>=3&&e<=7);
 FILE* f=fopen(argv[2],"r");assert(f);
 int k,w,r,u,p;
 while(fscanf(f,"%d%d%d%d%d",&k,&w,&r,&u,&p)==5){
  assert(0<=k&&k<=7&&0<=w&&w<=128&&2<=r&&r<=6);
  assert(!keys[r][u].empty());
  W[k][w].push_back({r,u,p});
  if(P[r].empty()){gen(r,1,1);assert(P[r].size()==(r==6?127:(r==2||r==5?2667:11811)));}
 }
 fclose(f);
 int x[7],sg[7];
 while(scanf("%d",&x[0])==1){
  for(int i=1;i<e;i++)assert(scanf("%d",&x[i])==1);
  for(int i=0;i<e;i++)assert(scanf("%d",&sg[i])==1);
  assert(scanf("%d",&k)==1);
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;
  for(int i=0;i<e;i++)v[x[i]]=sg[i];
  H(v);
  U Z=0;for(int i=0;i<128;i++)if((-v[i]+130)%3-1==0)Z|=U(1)<<i;
  w=128-pc(Z);
  Row d{};
  for(U s=Z;s;s&=s-1){
   int a=tz(s);
   for(U t=s&(s-1);t;t&=t-1)++d[a^tz(t)];
  }
  int mask=0;
  assert(!W[k][w].empty()&&W[k][w].size()<31);
  for(unsigned j=0;j<W[k][w].size();j++)if(possible(Z,d,W[k][w][j]))mask|=1<<j;
  for(int i=0;i<e;i++)printf("%d ",x[i]);for(int i=0;i<e;i++)printf("%d ",sg[i]);
  printf("k=%d w=%d geom=%d\n",k,w,mask);
 }
}
