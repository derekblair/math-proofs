#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
using U=uint32_t;
static U b(int x){return 1u<<x;}
static int pc(U u){return std::popcount(u);}
static int chi(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
static int wt(U m,int y){int k=0;for(;m;m&=m-1)k+=chi(std::countr_zero(m),y);return k;}
static int rank(U m){
 int z=std::countr_zero(m),r=0,piv[5]{};
 for(;m;m&=m-1)for(int v=std::countr_zero(m)^z;v;){
  int j=std::bit_width(unsigned(v))-1;
  if(piv[j])v^=piv[j];else{piv[j]=v;r++;break;}
 }
 return r;
}
int main(){
 std::map<U,std::set<U>> flat;
 // A nonzero inverse of size eight at peripheral cost two can only
 // have the two desired and two additional spectral labels.
 for(int a=1;a<31;a++)for(int c=a+1;c<31;c++)for(int n=0;n<8;n++){
  U P=0,N=0;
  for(int y=0;y<32;y++){
   int v=1+(n&1?-1:1)*chi(31,y)+(n&2?-1:1)*chi(a,y)+(n&4?-1:1)*chi(c,y);
   v=(v%3+3)%3;if(v)P|=b(y);if(v==2)N|=b(y);
  }
  if(pc(P)==8){assert(rank(P)==3);flat[P].insert(N&b(std::countr_zero(P))?N^P:N);}
 }
 assert(flat.size()==60);
 for(auto &[s,v]:flat)assert(v==std::set<U>{0});
 int A[32]{};
 for(int y=0;y<32;y++){
  A[y]=4;for(int x:{1,2,4,8,16,31})A[y]+=chi(x,y);
 }
 U H=0;for(int y=1;y<32;y++)if(A[y]==6)H|=b(y);
 assert(pc(H)==15);
 uint64_t shapes=0,quotient=0,tests=0,phase=0,physical=0;
 for(auto &[f,v]:flat)for(int a=0;a<32;a++)if(!(f&b(a)))for(int c=a+1;c<32;c++)if(!(f&b(c))){
  if(rank(f|b(a)|b(c))!=5)continue;
  for(U h=f;h;h&=h-1){int miss=std::countr_zero(h);U g=f^b(miss);
   for(U j=g;j;j&=j-1){int special=std::countr_zero(j);shapes++;
    bool ok=true;
    for(int y=1;y<32;y++){
     int u=wt(f,y)+2*chi(miss,y)+3*chi(special,y)+4*(chi(a,y)+chi(c,y));
     if(std::abs(u)+std::abs(A[y])>11){ok=false;break;}
    }
    if(!ok)continue;
    quotient++;
    for(int k=0;k<4;k++){
     U m=g|b(a)|b(c),n=b(special)|(k&1?b(a):0)|(k&2?b(c):0),t=0;
     tests++;
     for(int y=0;y<32;y++)if((wt(m,y)-2*wt(n,y))%3)t|=b(y);
     if(pc(t&~H)+2*pc(H&~t)!=6)continue;
     phase++;
     int B[21],r=0;
     for(int y=0;y<32;y++)for(int t=0;t<4;t++){
      int z=(m>>y&1)?1-2*int(n>>y&1):0;
      if(f>>y&1)for(int h=1;h<4;h++)z+=chi(t,h);
      if(z%3){assert(r<21);B[r++]=(y<<1)|(t&1)|((t&2)<<5);}
     }
     assert(r==21);bool good=true;
     for(int y=1;y<128;y++){
      int u=0,a=0;for(int x:B)u+=chi(x,y);
      for(int x:{0,1,2,4,8,16,32,62,64,65})a+=chi(x,y);
      if(std::abs(u)+std::abs(a)>11){good=false;break;}
     }
     if(good){physical++;printf("LIVE");for(int z:B)printf(" %d",z);puts("");}
    }
   }
  }
 }
 printf("rank-five spatial patterns %llu unsigned-quotient %llu main-phase-tests %llu main-cost-six %llu all-unsigned %llu\n",
 (unsigned long long)shapes,(unsigned long long)quotient,(unsigned long long)tests,(unsigned long long)phase,(unsigned long long)physical);
 assert(!physical);
}
