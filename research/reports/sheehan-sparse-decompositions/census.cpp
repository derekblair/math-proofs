#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
uint32_t bit(int v){return 1u<<v;}
bool red(int n,int x,int y){return (x+1)%n==y||(y+1)%n==x;}
bool con(int n,const vector<uint32_t>& A,uint32_t used){
 uint32_t rem=(bit(n)-1)&~used;
 uint32_t layer=rem&-rem;
 while(layer){
  rem&=~layer;uint32_t m=0;
  for(auto t=layer;t;t&=t-1)m|=A[__builtin_ctz(t)];
  layer=m&rem;
 }
 return !rem;
}
int dec(int n,const vector<uint32_t>& A){
 vector<uint32_t> B=A;
 int d=0;
 auto go=[&](auto&&f,int u,int first,uint32_t S)->void{
  if(!S){
   if(first>=u||!(B[u]&1))return;
   B[u]^=1;B[0]^=bit(u);
   d+=con(n,B,0);
   B[u]^=1;B[0]^=bit(u);
   return;
  }
  for(uint32_t t=S&A[u];t;t&=t-1){
   int v=__builtin_ctz(t);
   B[u]^=bit(v);B[v]^=bit(u);
   f(f,v,u==0?v:first,S^bit(v));
   B[u]^=bit(v);B[v]^=bit(u);
  }
 };
 go(go,0,0,(bit(n)-1)^1);
 assert(d%2==0&&d>=8);return d/2;
}
int main(int argc,char**argv){
 for(int n=atoi(argv[1]);n<=atoi(argv[2]);n++){
  vector<int>P(n);iota(P.begin(),P.end(),0);
  map<int,uint64_t> freq;
  uint64_t f3=0,f2=0;
  do{
   if(P.front()!=0||P[1]>P.back())continue;
   bool ok=true;
   for(int i=0;i<n;i++)if(red(n,P[i],P[(i+1)%n])){ok=false;break;}
   if(!ok)continue;
   vector<uint32_t>A(n);
   for(int i=0;i<n;i++){
    A[i]|=bit((i+1)%n)|bit((i+n-1)%n);
    A[P[i]]|=bit(P[(i+1)%n])|bit(P[(i+n-1)%n]);
   }
   int k=dec(n,A);freq[k]++;
   if(k==4){
    bool good=true;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!con(n,A,bit(i)|bit(j)))good=false;
    (good?f3:f2)++;
    if(good&&f3==1){
      cout<<"first 3-connected D4 blue";for(int v:P)cout<<" "<<v;cout<<endl;
    }
   }
  }while(next_permutation(P.begin()+1,P.end()));
  cout<<n<<" decompositions: ";for(auto [k,c]:freq)cout<<k<<":"<<c<<" ";cout<<" D4 3-con "<<f3<<" <3-con "<<f2<<endl;
 }
}
