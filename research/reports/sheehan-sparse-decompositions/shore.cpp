#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
uint32_t bit(int v){return 1u<<v;}
bool con(int n,const vector<uint32_t>&A){
 uint32_t rem=bit(n)-1,b=1;
 while(b){
  rem&=~b;uint32_t m=0;
  for(auto t=b;t;t&=t-1)m|=A[__builtin_ctz(t)];
  b=m&rem;
 }
 return !rem;
}
int sp(int n,vector<uint32_t>&A,int x,int y,int u,int v){
 if(x==y||u==v)return 0;
 vector<uint32_t>B=A;
 int ans=0;
 auto go=[&](auto&&f,int j,uint32_t S)->void{
  if(!S){ans+=con(n,B);return;}
  for(auto t=(S&A[j])&~(S!=bit(y)?bit(y):0);t;t&=t-1){
   int k=__builtin_ctz(t);
   B[j]^=bit(k);B[k]^=bit(j);
   f(f,k,S^bit(k));
   B[j]^=bit(k);B[k]^=bit(j);
  }
 };
 go(go,x,(bit(n)-1)^bit(x));
 return ans;
}
int main(int argc,char**argv){
 const int m=atoi(argv[1]);int top=atoi(argv[2]);
 for(int n=m;n<=top;n++){
  vector<int>P(n);iota(P.begin(),P.end(),0);
  map<array<int,4>,vector<int>>profiles;
  uint64_t ct=0;
  do{
   bool ok=true;for(int j=1;j<n;j++)if(abs(P[j]-P[j-1])==1){ok=false;break;}
   if(!ok)continue;
   ++ct;
   array<int,4>ports={0,n-1,P.front(),P.back()};
   int joins=0;
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(ports[i]==ports[j])joins|=bit(4*i+j);
   vector<uint32_t>A(n);
   for(int i=0;i+1<n;i++){A[i]|=bit(i+1);A[i+1]|=bit(i);A[P[i]]|=bit(P[i+1]);A[P[i+1]]|=bit(P[i]);}
   auto p0=sp(n,A,ports[0],ports[1],ports[2],ports[3]),
        p1=sp(n,A,ports[0],ports[2],ports[1],ports[3]),
        p2=sp(n,A,ports[0],ports[3],ports[1],ports[2]);
   assert(p0>=2&&p0%2==0&&p1%2==0&&p2%2==0);
   profiles.try_emplace({joins,p0,p1,p2},P);
  }while(next_permutation(P.begin(),P.end()));
  cout<<"order "<<n<<" shores "<<ct<<" profiles "<<profiles.size()<<endl;
  for(auto& [t,p]:profiles){cout<<n;for(int a:t)cout<<" "<<a; for(int x:p)cout<<" "<<x;cout<<endl;}
 }
}
