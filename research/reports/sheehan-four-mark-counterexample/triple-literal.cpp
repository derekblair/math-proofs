#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
bool R(int a,int b,int n){return (a+1)%n==b||(b+1)%n==a;}
int redMask(int a,int b,int n){return (a+1)%n==b?1<<a:(b+1)%n==a?1<<b:0;}
int canonical(int mask,int n){
 int best=mask;
 for(int t=0;t<n;t++)for(int s:{-1,1}){
  int z=0;
  for(int v=0;v<n;v++)if(mask>>v&1){
   int j=(n*2+s*v+t-(s<0))%n;
   z|=1<<j;
  }
  best=min(best,z);
 }
 return best;
}
bool verify(const V&B,const V&T,uint64_t& work){
 int n=B.size();
 V A(n);
 for(int v=0;v<n;v++)A[v]=(1<<((v+n-1)%n))|(1<<((v+1)%n));
 for(int j=0;j<n;j++){
  int x=B[j],y=B[(j+1)%n];
  A[x]|=1<<y;A[y]|=1<<x;
 }
 uint64_t all=(1ull<<T.size())-1,once=0,twice=0;
 auto go=[&](auto&&self,int S,int head,int first,int M)->void{
  ++work;
  if(!S){
   if(first>=head||!(A[head]&1))return;
   M|=redMask(head,0,n);
   uint64_t hits=0;
   for(size_t i=0;i<T.size();i++)if((M&T[i])==T[i])hits|=1ull<<i;
   twice|=hits&once;
   once|=hits;
   return;
  }
  for(int a=S&A[head]; a&&twice!=all; a&=a-1){
   int v=countr_zero(unsigned(a));
   self(self,S^(1<<v),v,head?first:v,M|redMask(head,v,n));
  }
 };
 go(go,((1<<n)-1)^1,0,0,0);
 return twice==all;
}
int main(int argc,char**argv){
 for(int n=atoi(argv[1]);n<=atoi(argv[2]);n++){
  set<int> orbits;
  for(unsigned s=1;s<1u<<n;s++)
   if(popcount(s)==3&&!(s&((s<<1)|(s>>(n-1)))))orbits.insert(canonical(s,n));
  V T(orbits.begin(),orbits.end()),B(n);iota(B.begin(),B.end(),0);
  uint64_t work=0,checks=0;
  do{
   if(B[1]>=B.back())continue;
   bool ok=true;
   for(int i=0;i<n;i++)if(R(B[i],B[(i+1)%n],n)){ok=false;break;}
   if(!ok)continue;
   if(!verify(B,T,work)){cerr<<"unresolved:";for(int v:B)cerr<<" "<<v;cerr<<endl;return 5;}
   ++checks;
  }while(next_permutation(B.begin()+1,B.end()));
  cout<<"literal "<<n<<" blue "<<checks<<" mark orbits "<<T.size()
      <<" trials "<<checks*T.size()<<" traversed "<<work<<endl;
 }
}
