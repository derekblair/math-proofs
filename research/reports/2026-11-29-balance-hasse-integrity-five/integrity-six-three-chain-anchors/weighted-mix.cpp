#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int K=9;
using B=array<uint64_t,K>;
vector<B> G;vector<int> W; vector<int> best, path;
int maxw=0; long long calls=0, cap;
void set1(B&b,int u){b[u/64]|=1ull<<(u%64);}
void clr(B&b,int u){b[u/64]&=~(1ull<<(u%64));}
int pop(const B&b){for(int z=0;z<K;z++)if(b[z])return 64*z+__builtin_ctzll(b[z]);return -1;}
#include "mix.inc"
uint64_t reject=0;
void solve(B b,int value,const Cover& C){
 if(calls==cap)return;
 calls++;
 if(value>maxw)maxw=value,best=path;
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
  if(Bd[j]+value<=maxw||calls==cap)return;
  int u=ord[j];clr(b,u);B c={};for(int z=0;z<K;z++)c[z]=b[z]&G[u][z];
  Cover D;if(!C.push(u,D)){reject++;continue;}
  path.push_back(u);solve(c,value+W[u],D);path.pop_back();
 }
}
int main(int argc,char**argv){
 int k=atoi(argv[1]);cap=atoll(argv[2]);ifstream f("major"+to_string(k));assert(f);
 int n,m;f>>n>>m;assert(n<=K*64);G.resize(n);W.resize(n);I.resize(n);T.resize(n);B b={};
 for(int i=0;i<n;i++){int d;f>>d;W[i]=d-3;vector<int>D(d);for(int &x:D)f>>x;classify(i,D);set1(b,i);}
 for(int i,j;f>>i>>j;)set1(G[i],j),set1(G[j],i);
 solve(b,0,{});
 cout<<k<<" max "<<maxw+3<<" calls "<<calls<<" capped "<<(calls==cap)<<" rejected "<<reject<<" witness:";
 for(int u:best) cout<<" "<<u; cout<<"\n";
}
