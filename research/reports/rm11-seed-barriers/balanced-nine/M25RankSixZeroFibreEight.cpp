#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdio>
#include <vector>
using namespace std;
using V=array<int,128>;
int chi(int x,int y){return popcount(unsigned(x&y))%2?-1:1;}
int sig(int v){for(int p:{6,-2,-10,-18}){if(v==p)return 1;if(v==-p)return -1;}return 0;}
void H(V&v){for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(!(y&b)){int u=v[y],w=v[y|b];v[y]=u+w;v[y|b]=u-w;}}
int polar_rank(V q){
 for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(y&b)q[y]^=q[y^b];
 for(int y=0;y<128;y++)if(popcount(unsigned(y))>2&&q[y])return -1;
 array<int,7> R{};int rank=0;
 for(int i=0;i<7;i++){
  int z=0;for(int j=0;j<7;j++)if(i!=j)z|=q[(1<<i)|(1<<j)]<<j;
  while(z){int a=countr_zero(unsigned(z));if(R[a])z^=R[a];else{R[a]=z;++rank;break;}}
 }
 return rank;
}
int main(){
 V F{},A{};char s[8];assert(scanf("%7s",s)==1);
 for(int x=0;x<64;x++)assert(scanf("%d",&F[x])==1);
 for(int x=64;x<128;x++)F[x]=F[x-64];
 for(int x=0;x<64;x++)assert(scanf("%d",&A[x])==1);
 V a=F;H(a);assert(a==A);
 vector<int>S;
 for(int x=0;x<128;x++)if(!F[x])S.push_back(x);
 assert(S.size()==16&&count_if(A.begin(),A.end(),[](int t){return t%3!=0;})==8);
 array<int,8> P{};
 long long sets=0,signs=0,legal=0,phase=0,pins=0;
 auto search=[&](auto self,int x,int k)->void{
  if(k<8){
   for(int i=x;i<=16-(8-k);i++){P[k]=S[i];self(self,i+1,k+1);}
   return;
  }
  ++sets;
  for(int e=0;e<256;e++){
   ++signs;
   V W{},Q{};
   bool ok=true;
   for(int y=0;y<128;y++){
    int t=0;
    for(int j=0;j<8;j++)t+=(1-2*(e>>j&1))*chi(P[j],y);
    int u=sig(A[y]-3*t);
    if(!u){ok=false;break;}
    W[y]=u;Q[y]=u<0;
   }
   if(!ok)continue;++legal;
   if(polar_rank(Q)!=6)continue;++phase;
   H(W);
   for(int j=0;j<8;j++)if(W[P[j]]&&W[P[j]]!=16*(1-2*(e>>j&1)))ok=false;
   if(ok)++pins;
  }
 };
 search(search,0,0);
 assert(sets==12870&&signs==3294720);
 printf("supports %lld signs %lld palette %lld rank-six %lld pins %lld\n",sets,signs,legal,phase,pins);
}
