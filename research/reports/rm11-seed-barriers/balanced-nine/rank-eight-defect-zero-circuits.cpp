#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=array<unsigned,8>;
int q(V B,unsigned v){int a=0;for(int i=0;i<8;i++)if(v>>i&1)a^=popcount(v&B[i]&(~0u<<(i+1)))&1;return a;}
bool inv(V M,V& B){
 for(int i=0;i<8;i++)M[i]|=1u<<(i+8);
 for(int i=0;i<8;i++){
  int j=i;while(j<8&&!(M[j]>>i&1))j++;
  if(j==8)return false;
  swap(M[i],M[j]);
  for(int j=0;j<8;j++)if(j!=i&&(M[j]>>i&1))M[j]^=M[i];
 }
 for(int i=0;i<8;i++)B[i]=M[i]>>8;
 return true;
}
int main(int argc,char**argv){
 assert(argc==2);int h=atoi(argv[1]),n=h-9;assert(h==12||h==14);
 vector<unsigned>T;for(unsigned i=1;i<(1u<<n);i++)if(popcount(i)%2)T.push_back(i);
 V r{};map<int,unsigned> geom,phase;
 auto f=[&](auto&&self,size_t low,int i)->void{
  if(i<8){for(size_t j=low;j<T.size();j++){r[i]=T[j];self(self,j,i+1);}return;}
  vector<unsigned>A(n);
  for(int i=0;i<8;i++)for(int j=0;j<n;j++)A[j]|=((r[i]>>j)&1)<<i;
  auto a=A;sort(a.begin(),a.end());
  for(int j=0;j<n;j++)if(popcount(a[j])<2||(j&&a[j]==a[j-1]))return;
  V M,B;
  for(int i=0;i<8;i++){M[i]=1u<<i;for(int j=0;j<n;j++)if(r[i]>>j&1)M[i]^=A[j];}
  if(!inv(M,B))return;
  for(unsigned x:A)if(q(B,x))return;
  int sigma=0;
  // Signed Walsh DC column by the quadratic sum.
  for(int i=0;i<256;i++)sigma+=1-2*q(B,i);
  assert(abs(sigma)==16);
  int wt=128-sigma/2;geom[wt]++;
  const int eps=sigma/16;
  if((h+2*eps)%8)return;
  for(int i=0;i<8;i++){
   unsigned x=0;for(int j=0;j<8;j++)x|=(M[j]>>i&1)<<j;
   const int ed=eps*(1-2*q(B,x));
   if((h-2*(1+popcount(r[i]))+2*ed)%8)return;
  }
  phase[wt]++;
 };
 f(f,0,0);
 for(auto [w,k]:geom)cout<<h<<" zeros wt "<<w<<" geometry "<<k<<" zero-low phase "<<phase[w]<<endl;
}
