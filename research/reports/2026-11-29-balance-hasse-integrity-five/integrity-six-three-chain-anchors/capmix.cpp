#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int K=11;
using Mask=array<uint64_t,K>;
vector<Mask> G;
vector<int> vsz;
int n,e;
uint64_t calls=0,limit=20000000;
vector<uint64_t> hist;
int mx=2;
int depth=0;
void put(Mask&M,int i){M[i/64]|=1ull<<(i%64);}
#include "mix.inc"
uint64_t reject=0;
void scan(Mask C,int count,int N,const Cover& cover){
 if(calls>=limit)return;
 calls++;
 hist[N]++;mx=max(mx,N);depth=max(depth,count);
 for(int z=0;z<K;z++)while(C[z]){
  int i=64*z+__builtin_ctzll(C[z]);C[z]&=C[z]-1;
  Mask S;for(int j=0;j<K;j++)S[j]=C[j]&G[i][j];
  Cover D;if(!cover.push(i,D)){reject++;continue;}
  scan(S,count+1,N+vsz[i],D);
  if(calls>=limit)return;
 }
}
int main(int argc,char**argv){
 e=atoi(argv[1]);if(argc>2)limit=stoull(argv[2]);
 string path="./";ifstream base(path+"major"+to_string(e));
 int N,m,k;base>>n>>m;assert(n<=704);
 G.resize(n);vsz.resize(n);I.resize(n);T.resize(n);hist.resize(4*n+3);
 Mask C{};
 for(int i=0;i<n;i++){
  put(C,i);
  base>>vsz[i];vector<int>D(vsz[i]);for(int &v:D)base>>v;classify(i,D);
  vsz[i]-=3;
 }
 int i,j;while(base>>i>>j)put(G[i],j);
 scan(C,0,3,{});
 cout<<"branch "<<e<<" calls "<<calls<<" capped "<<(calls==limit)<<" rejected "<<reject<<" max n "<<mx<<" depth "<<depth<<" hist:";
 for(int i=2;i<=mx;i++)cout<<" "<<i<<":"<<hist[i];cout<<"\n";
}
