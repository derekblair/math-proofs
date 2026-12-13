#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;using V=uint64_t;
static U parse(const char*s){U v=0;while(*s){assert(*s>='0'&&*s<='9');v=10*v+(*s++-'0');}return v;}
static bool at_most(V x,int e,U cap){
 U q=1;if(x==0)return e>0||cap>=1;
 for(;e--;){
  if(q>cap/x)return false;
  q*=x;
 }
 return true;
}
static V iroot(U n,int k){
 if(!n)return 0;
 V a=V(k==3 ? cbrtl((long double)n) : powl((long double)n,1.L/k));
 while(at_most(a+1,k,n))++a;
 while(!at_most(a,k,n))--a;
 return a;
}
static V count(U L,U H,size_t idx,const vector<unsigned>& p){
 // Count cubefull products in (L,H] with prime factors in p[idx:].
 if(L>=H)return 0;
 V ans=(L==0&&H>=1);
 if(idx>=p.size()||U(p[idx])*p[idx]>H)return ans;
 const V split=iroot(H,4);
 size_t j=idx;
 for(;j<p.size()&&p[j]<=split;j++){
  U z=p[j],v=z*z;
  for(;;){ans+=count(L/v,H/v,j+1,p);if(v>H/z)break;v*=z;}
 }
 if(j==p.size())return ans;
 for(int e=2;at_most(p[j],e,H);e++){
  auto hi=upper_bound(p.begin()+j,p.end(),iroot(H,e));
  auto lo=upper_bound(p.begin()+j,hi,iroot(L,e));
  ans+=hi-lo;
 }
 return ans;
}
int main(int argc,char**argv){
 assert(argc>=3&&argc%2==1);
 U maxH=0;for(int i=2;i<argc;i+=2)maxH=max(maxH,parse(argv[i]));
 V B=iroot(maxH,2);
 vector<bool> vis(B+1);vector<unsigned> p;
 for(V i=2;i<=B;i++)if(!vis[i]){
  if(i!=3)p.push_back(i);
  if(i*i<=B)for(V j=i*i;j<=B;j+=i)vis[j]=1;
 }
 for(int i=1;i<argc;i+=2){
  auto L=parse(argv[i]),H=parse(argv[i+1]);
  V total=0;
  for(U t=1;t<=H;){
    total+=count(L/t,H/t,0,p);
    if(t>H/3)break;
    t*=3;
  }
  cout<<"("<<argv[i]<<","<<argv[i+1]<<"] 3-free-primes="<<p.size()<<" count-with-powers-of-3="<<total<<endl;
 }
}
