#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int K=5;
using Mask=array<uint64_t,K>;
vector<Mask> G;
vector<int> vsz;
int n,e;
uint64_t calls=0,limit=20000000;
uint64_t startOrdinal=0;
vector<uint64_t> hist;
int mx=2;
int depth=0;
void put(Mask&M,int i){M[i/64]|=1ull<<(i%64);}
struct Type{ vector<uint64_t> d,u; };
vector<Type> X;
#include "mix.inc"
vector<int> sel;
uint64_t vgc=0,low=0,miss=0,chains=0;
ofstream reslog;
#include "exact-ordered.inc"
int quick(const uint64_t *D0,const uint64_t *U0,int n){
 uint64_t D[64],U[64],C[64];
 assert(n<64);
 for(int i=0;i<n;i++){
  D[i]=D0[i];U[i]=U0[i];
  if(i>=3){
   for(int a=0;a<3;a++)if(D0[i]>>a&1)D[i]|=D0[a];
   for(int a=0;a<3;a++)if(U0[i]>>a&1)U[i]|=U0[a];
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
void scan(Mask C,int count,int N,uint64_t*D,uint64_t*U,const Cover& cover){
 if(calls>=limit)return;
 calls++;
 hist[N]++;mx=max(mx,N);depth=max(depth,count);
 if(N<=14)low++;
 else{
  int q=calls<=startOrdinal?3:quick(D,U,N);
  if(q==3){}else if(q==1)vgc++;else if(q==2)chains++;else{
   miss++;if(N>=startN&&N<=endN){
    target++;if(exactrow(N)){exact++;histok[N]++;}else{misses++;reslog<<N<<":";for(int z:sel)reslog<<" "<<z;reslog<<"\n";reslog.flush();}
   }
  }
 }
 if(calls%10000000==0)cerr<<"verified prefix "<<calls<<" exact "<<target<<" misses "<<misses<<" probes "<<probe<<" cross "<<crossProbe<<endl;
 for(int z=0;z<K;z++)while(C[z]){
  int i=64*z+__builtin_ctzll(C[z]);C[z]&=C[z]-1;
  Mask S;for(int j=0;j<K;j++)S[j]=C[j]&G[i][j];
  Cover H;if(!cover.push(i,H))continue;
  if(N+vsz[i]>endN)continue;
  const auto& Z=X[i];
  auto lift=[&](uint64_t x){return (x&7)|((x&~7)<<(N-3));};
  auto d0=D[0],d1=D[1],d2=D[2],u0=U[0],u1=U[1],u2=U[2];
  D[0]|=lift(Z.d[0]);D[1]|=lift(Z.d[1]);U[0]|=lift(Z.u[0]);U[1]|=lift(Z.u[1]);D[2]|=lift(Z.d[2]);U[2]|=lift(Z.u[2]);
  for(int k=3;k<vsz[i]+3;k++){D[N+k-3]=lift(Z.d[k]);U[N+k-3]=lift(Z.u[k]);}
  sel.push_back(i);valid[sel.size()]=false;
  scan(S,count+1,N+vsz[i],D,U,H);
  sel.pop_back();D[0]=d0;D[1]=d1;U[0]=u0;U[1]=u1;D[2]=d2;U[2]=u2;
  if(calls>=limit)return;
 }
}
#ifndef ORDERED_AUDIT
int main(int argc,char**argv){
 e=atoi(argv[1]);if(argc>2)limit=stoull(argv[2]);if(argc>3)startN=atoi(argv[3]);if(argc>4)endN=atoi(argv[4]);if(argc>5)startOrdinal=stoull(argv[5]);setup();
 string path="/tmp/vi6-three/";ifstream base(path+"major"+to_string(e));assert(base);
 int m;base>>n>>m;assert(n<=K*64);
 G.resize(n);vsz.resize(n);X.resize(n);T.resize(n);I.resize(n);hist.resize(4*n+3);reslog.open(path+"exact-misses-"+to_string(e)+".txt");
 Mask C{};
 for(int i=0;i<n;i++){
  put(C,i);
  base>>vsz[i];auto&A=X[i];A.d.resize(vsz[i]);A.u.resize(vsz[i]);
  for(int j=0;j<vsz[i];j++)base>>A.d[j];
  for(int j=0;j<vsz[i];j++)for(int k=0;k<vsz[i];k++)if(A.d[j]>>k&1)A.u[k]|=1ull<<j;
  vector<int>d(A.d.begin(),A.d.end());classify(i,d);vsz[i]-=3;localinit(d);
 }
 int i,j;while(base>>i>>j)put(G[i],j);
 uint64_t D[64]={0,1,3},U[64]={6,4,0};scan(C,0,3,D,U,{});
 cout<<"exact rows "<<target<<" hits "<<exact<<" miss "<<misses<<" local probes "<<probe<<" maxprobe "<<maxProbe<<" cross probes "<<crossProbe<<"\n";
 for(int z=startN;z<=endN;z++)cout<<" "<<z<<":"<<histok[z];cout<<"\n";
 cout<<"branch "<<e<<" calls "<<calls<<" capped "<<(calls==limit)<<" max n "<<mx<<" depth "<<depth<<" low "<<low<<" vg "<<vgc<<" chain "<<chains<<" residual "<<miss<<" hist:";
 for(int i=2;i<=mx;i++)cout<<" "<<i<<":"<<hist[i];cout<<"\n";
}
#endif
