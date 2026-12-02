#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int K=10;
using Mask=array<uint64_t,K>;
vector<Mask> G;
vector<int> vsz;
int n,e;
uint64_t calls=0,limit=20000000;
vector<uint64_t> hist;
int mx=2;
int depth=0;
void put(Mask&M,int i){M[i/64]|=1ull<<(i%64);}
struct Type{ vector<uint64_t> d,u; };
vector<Type> T;
vector<int> sel;
uint64_t vgc=0,low=0,miss=0,chains=0;
ofstream reslog;
int quick(const uint64_t *D0,const uint64_t *U0,int n){
 uint64_t D[64],U[64],C[64];
 assert(n<64);
 for(int i=0;i<n;i++){
  D[i]=D0[i];U[i]=U0[i];
  if(i>=2){
   if(D0[i]&1)D[i]|=D0[0];if(D0[i]&2)D[i]|=D0[1];
   if(U0[i]&1)U[i]|=U0[0];if(U0[i]&2)U[i]|=U0[1];
  }
  C[i]=D[i]|U[i]|1ull<<i;
 }
 auto chain=[&](uint64_t x){
  for(auto y=x;y;y&=y-1)if(x&~C[__builtin_ctzll(y)])return false;
  return true;
 };
 bool nc=false;
 for(int i=0;i<n;i++)for(auto S=((1ull<<n)-1)&~((2ull<<i)-1)&~C[i];S;S&=S-1){
  int j=__builtin_ctzll(S);nc=true;
  if(D[i]==D[j]&&chain(U[i]&~U[j])&&chain(U[j]&~U[i]))return 1;
  if(U[i]==U[j]&&chain(D[i]&~D[j])&&chain(D[j]&~D[i]))return 1;
 }
 return nc?0:2;
}
void scan(Mask C,int count,int N,uint64_t*D,uint64_t*U){
 if(calls>=limit)return;
 calls++;
 hist[N]++;mx=max(mx,N);depth=max(depth,count);
 if(N<=14)low++;
 else{
  int q=quick(D,U,N);
  if(q==1)vgc++;else if(q==2)chains++;else{
   miss++;if(miss<=3000000){for(int z:sel)reslog<<z<<" ";reslog<<"\n";}
  }
 }
 for(int z=0;z<K;z++)while(C[z]){
  int i=64*z+__builtin_ctzll(C[z]);C[z]&=C[z]-1;
  Mask S;for(int j=0;j<K;j++)S[j]=C[j]&G[i][j];
  const auto& Z=T[i];
  auto lift=[&](uint64_t x){return (x&3)|((x&~3)<<(N-2));};
  auto d0=D[0],d1=D[1],u0=U[0],u1=U[1];
  D[0]|=lift(Z.d[0]);D[1]|=lift(Z.d[1]);U[0]|=lift(Z.u[0]);U[1]|=lift(Z.u[1]);
  for(int k=2;k<vsz[i]+2;k++){D[N+k-2]=lift(Z.d[k]);U[N+k-2]=lift(Z.u[k]);}
  sel.push_back(i);
  scan(S,count+1,N+vsz[i],D,U);
  sel.pop_back();D[0]=d0;D[1]=d1;U[0]=u0;U[1]=u1;
  if(calls>=limit)return;
 }
}
int main(int argc,char**argv){
 e=atoi(argv[1]);if(argc>2)limit=stoull(argv[2]);
 string path="";ifstream base(path+"edgebase"+to_string(e)+".txt"),in(path+"edgemajority"+to_string(e)+".txt");
 int N,m,k;in>>n>>k;base>>N>>m;assert(n==N&&n<=640);
 G.resize(n);vsz.resize(n);T.resize(n);hist.resize(4*n+3);reslog.open(path+"resid-"+to_string(e)+".txt");
 Mask C{};
 for(int i=0;i<n;i++){
  bool keep;in>>keep;if(keep)put(C,i);
  base>>vsz[i];auto&A=T[i];A.d.resize(vsz[i]);A.u.resize(vsz[i]);
  for(int j=0;j<vsz[i];j++)base>>A.d[j];
  for(int j=0;j<vsz[i];j++)for(int k=0;k<vsz[i];k++)if(A.d[j]>>k&1)A.u[k]|=1ull<<j;
  vsz[i]-=2;
 }
 int i,j;while(in>>i>>j)put(G[i],j);
 uint64_t D[64]={0,(uint64_t)e},U[64]={2ull*e};scan(C,0,2,D,U);
 cout<<"branch "<<e<<" calls "<<calls<<" capped "<<(calls==limit)<<" max n "<<mx<<" depth "<<depth<<" low "<<low<<" vg "<<vgc<<" chain "<<chains<<" residual "<<miss<<" hist:";
 for(int i=2;i<=mx;i++)cout<<" "<<i<<":"<<hist[i];cout<<"\n";
}
