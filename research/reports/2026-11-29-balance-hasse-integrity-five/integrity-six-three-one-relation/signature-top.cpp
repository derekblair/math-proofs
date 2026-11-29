#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int K=9;
using B=array<uint64_t,K>;
vector<B> G;
vector<int> W;vector<vector<int>> opt;
struct Rel {vector<uint32_t>x,y;};
vector<Rel> rel;
vector<int> rIndex;
int n=0;
vector<int> best, path;
vector<uint32_t> bd;
int maxw=0; long long calls=0,cap,fail=0,cspFailure=0,tick=0;
void set1(B&b,int u){b[u/64]|=1ull<<(u%64);}
void clr(B&b,int u){b[u/64]&=~(1ull<<(u%64));}
int pop(const B&b){for(int z=0;z<K;z++)if(b[z])return 64*z+__builtin_ctzll(b[z]);return -1;}
void kernel(const vector<uint32_t>&V, const vector<uint32_t>&W,uint32_t &x,uint32_t &y){
 uint32_t gone=0,Z=0;
 for(auto a=x;a;a&=a-1){int q=__builtin_ctz(a);Z|=V[q];if(!(V[q]&y))gone|=1u<<q;}
 x^=gone;y&=Z;
}
bool propagate(vector<uint32_t>&dom){
 bool change=true;int count=path.size();assert(count==(int)dom.size());
 while(change){
  change=false;
  for(int i=0;i<count;i++)for(int j=i+1;j<count;j++){
   int u=path[i],v=path[j];int l=rIndex[u*n+v];assert(l>=0);
   auto &r=rel[l];auto& x=dom[i];auto& y=dom[j];auto a=x,b=y;
   if(u<v)kernel(r.x,r.y,x,y);else kernel(r.y,r.x,x,y);
   if(!x||!y)return false;
   change|=(x!=a||y!=b);
  }
 }
 return true;
}
bool exactCsp(vector<uint32_t>&dom){
 int pos=-1,k=33;
 for(int i=0;i<(int)dom.size();i++){
  int b=__builtin_popcount(dom[i]);
  if(b>1&&b<k)pos=i,k=b;
 }
 if(pos<0)return true;
 for(auto a=dom[pos];a;a&=a-1){
  auto c=dom;c[pos]=a&-a;
  if(propagate(c)&&exactCsp(c))return true;
 }
 return false;
}
bool doCsp=false; int goal=33; uint64_t emitted=0;
void solve(B b,int value,const vector<uint32_t>&dom){
 if(calls==cap)return;
 calls++;
 if(value+3>=goal){
  assert(value+3==goal);
  cout<<goal<<":";for(int i:path)cout<<" "<<i;cout<<"\n";emitted++;
  return;
 }
 if(pop(b)<0)return;
 vector<int> ord,Bd;
 B left=b;int bound=0;
 while(pop(left)>=0){
  B rem=left;int mx=0;
  for(int u;(u=pop(rem))>=0;){
   clr(left,u);clr(rem,u);for(int z=0;z<K;z++)rem[z]&=~G[u][z];
   mx=max(mx,W[u]);ord.push_back(u);Bd.push_back(bound+mx);
  }
  bound+=mx;
 }
 for(int j=(int)ord.size()-1;j>=0;j--){
  if(Bd[j]+value+3<goal||calls==cap)return;
  int u=ord[j];clr(b,u);B c={};for(int z=0;z<K;z++)c[z]=b[z]&G[u][z];
  path.push_back(u);
  vector<uint32_t>D=dom;D.push_back((1u<<opt[u].size())-1);
  if(!propagate(D))fail++;
  else if(doCsp&&!exactCsp(D))cspFailure++;
  else solve(c,value+W[u],D);
  path.pop_back();
 }
}
#ifndef SIG_NO_DRIVER
int main(int argc,char**argv){
 int k=atoi(argv[1]);cap=atoll(argv[2]);doCsp=argc>3&&atoi(argv[3]);if(argc>4)goal=atoi(argv[4]);
 ifstream f("signature"+to_string(k));assert(f);
 int m;f>>n>>m;assert(n<=K*64);G.resize(n);W.resize(n);opt.resize(n);rIndex.assign(n*n,-1);B b={};
 for(int i=0;i<n;i++){
  int d;f>>W[i]>>d;assert(d<32);opt[i].resize(d);for(int&x:opt[i])f>>x;
  if(d)set1(b,i);
 }
 int rows=0;for(int i,j,h;f>>i>>j>>h;){rows++;
  if(!h)continue;
  set1(G[i],j);set1(G[j],i);
  auto &x=opt[i],&y=opt[j];
  Rel R;R.x.resize(x.size());R.y.resize(y.size());
  for(int a,b;h--;){
   f>>a>>b;a=lower_bound(x.begin(),x.end(),a)-x.begin();b=lower_bound(y.begin(),y.end(),b)-y.begin();
   assert(a<(int)x.size()&&b<(int)y.size());R.x[a]|=1u<<b;R.y[b]|=1u<<a;
  }
  rIndex[i*n+j]=rIndex[j*n+i]=rel.size();rel.push_back(move(R));
 }
 assert(rows==m);
 solve(b,0,{});
 cerr<<"top complete "<<emitted<<" calls "<<calls<<" cap "<<(calls==cap)<<"\n";
}
#endif
