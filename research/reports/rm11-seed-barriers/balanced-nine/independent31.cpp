#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int sgn(unsigned n){return 1-2*(popcount(n)&1);}
int main(){
 const vector<int>S{0,1,2,4,8,16,32,64,124,115,86,57};
 array<int,128> U{}; vector<int> D;
 for(int y=1;y<128;y++){for(int x:S)U[y]+=sgn(x&y);if(abs(U[y])==6)D.push_back(y);}
 assert(D.size()==16);
 auto code=[&](int m){unsigned a=0;for(int j=0;j<16;j++)a|=unsigned((m&D[j])==m)<<j;return a;};
 array<int,65536> inv; inv.fill(-1);
 for(int l=0;l<128;l++){unsigned a=0;for(int j=0;j<16;j++)a|=unsigned(popcount(unsigned(l&D[j]))&1)<<j;assert(inv[a]==-1);inv[a]=l;}
 vector<unsigned> L;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)L.push_back(code((1<<i)|(1<<j)));
 int quad=0,profiles=0,spectra=0,witnesses=0;array<int,128> fail{};
 unsigned v=0;
 for(unsigned q=0;q<(1u<<21);q++){
  if(q)v^=L[countr_zero(q)];
  int l=inv[v^65535];if(l<0)continue;
  quad++;
  unsigned k=q^(q>>1);
  array<int,128> F{};F[0]=19;
  vector<int>P,N;int A=128*19-19*19;
  for(int y=1;y<128;y++){
   int w=popcount(unsigned(l&y))&1;int z=0;
   for(int i=0;i<7;i++)for(int j=i+1;j<7;j++,z++)if(((k>>z)&1)&&((y>>i)&1)&&((y>>j)&1)) w^=1;
   int g=w?-1:3;F[y]=g;A-=g*g;
   if(!U[y]&&w)P.push_back(y);
   if(abs(U[y])<=2&&!w)N.push_back(y);
  }
  if(A<0||A%16)continue;
  for(int p=0;p<=int(P.size());p++){
   int n=A/16-3*p;if(n<0||n>int(N.size()))continue;
   assert(p==16&&P.size()==16&&n==38&&N.size()==40);
   profiles++;
   for(int y:P)F[y]=7;
   for(int y:N)F[y]=-5;
   for(int i=0;i<(int)N.size();i++)for(int j=i+1;j<(int)N.size();j++){
    auto G=F;G[N[i]]=3;G[N[j]]=3;spectra++;
    for(int h=1;h<128;h*=2)for(int x=0;x<128;x+=2*h)for(int a=x;a<x+h;a++){
     int u=G[a],w=G[a+h];G[a]=u+w;G[a+h]=u-w;
    }
    int x=0;while(x<128&&(G[x]==0||G[x]==128))x++;
    if(x<128)fail[x]++;else witnesses++;
   }
  }
 }
 assert(quad==4096&&profiles==9&&spectra==7020&&witnesses==0);
 assert(fail[1]==5880&&fail[2]==1056&&fail[3]==84);
 cout<<"terminal quadratics "<<quad<<" profiles "<<profiles<<" spectra "<<spectra<<" witnesses "<<witnesses<<" failures "<<fail[1]<<","<<fail[2]<<","<<fail[3]<<"\n";
}
