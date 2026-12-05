#include <bit>
#include <cstdio>
using namespace std;
int main() {
 for (unsigned S=0;S<65536;S++) if (popcount(S)==6) {
  const unsigned first=S&-S, rest=S^first;
  for (unsigned T=rest;;T=(T-1)&rest) {
   int A[16]{};
   for(int x=0;x<16;x++)if(S>>x&1)A[x]=(T>>x&1)?-1:1;
   for(int j=1;j<16;j*=2)for(int y=0;y<16;y++)if(!(y&j)){int p=A[y],q=A[y|j];A[y]=p+q;A[y|j]=p-q;}
   unsigned E=0,P=0;
   for(int y=0;y<16;y++){int v=(A[y]%3+3)%3;if(v)E|=1u<<y;if(v==2)P|=1u<<y;}
   if(popcount(E)==9)printf("%u %u %u\n",E,S,P);
   if (!T)break;
  }
 }
}
