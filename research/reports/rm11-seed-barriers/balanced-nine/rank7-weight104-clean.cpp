#include <cstdlib>
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
using U=uint32_t;
static U bit(int x){return U(1)<<x;}
static int pc(U x){return std::popcount(x);}
static int chi(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
int main(){
 U J=1;for(int i=0;i<5;i++)J|=bit(1<<i);
 U K=0;for(int i=0;i<32;i++)if(J>>i&1)K|=bit(i^31);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 U F=0,canonical=0;
 for(int x=0;x<32;x++){
  int w=0;for(int y=0;y<32;y++)if(J>>y&1)w+=chi(x,y);
  int a=((2*w)%3+3)%3;
  if(a)F|=bit(x);
  if(a==2)canonical|=bit(x);
 }
 assert(pc(F)==21);
 std::vector<int>S;for(U f=F;f;f&=f-1)S.push_back(std::countr_zero(f));
 auto expand=[&](unsigned x){U n=0;for(int i=0;i<21;i++)if(x>>i&1)n|=bit(S[i]);return n;};
 auto sub=[&](U n){unsigned out=0;for(int i=0;i<21;i++)if(n>>S[i]&1)out|=1u<<i;return out;};
 const unsigned par=sub(F&C[31]);
 auto bmask=[&](unsigned z){
  U n=expand(z),w=0;
  for(int y=0;y<32;y++)if((21-2*pc(F&(n^C[y])))%3)w|=bit(y);
  return w;
 };
 auto defect=[](U w,U goal){return pc(w&~goal)+2*pc(goal&~w);};
 unsigned cnt=1u<<21;
 std::vector<uint8_t> costs(cnt);
 std::vector<unsigned> low;
 U plus=0,minus=0,neg=0;unsigned packed=0;
 for(int y=0;y<32;y++){
  int w=((21-2*pc(F&C[y]))%3+3)%3;
  if(w==1)plus|=bit(y);
  if(w==2)minus|=bit(y);
 }
 std::array<uint64_t,65> all{};
 for(unsigned i=0;i<cnt;i++){
  if(i){
   int j=std::countr_zero(i),z=S[j];U x=bit(z);
   U b=neg&x?~C[z]:C[z],a=~b,k=~(plus|minus);
   U pp=(k&a)|(minus&b),mm=(k&b)|(plus&a);
   plus=pp;minus=mm;neg^=x;packed^=1u<<j;
  }
  U w=plus|minus;
  if(i%32749==0)assert(bmask(packed)==w);
  int d=defect(w,J);
  assert(d%3==0);
  costs[packed]=d;all[d]++;
  if(d<=6)low.push_back(packed);
 }
 assert(defect(bmask(sub(canonical)),J)==0&&defect(bmask(sub(canonical)^par),K)==0);
 unsigned sites[10]={0,1,2,4,8,16,32,62,64,65};
 uint64_t joined=0,feasible=0;
 for(int fix:{0,3}){
  unsigned fixed=sub(canonical)^(fix==3?par:0);
  uint64_t local=0,hits=0;
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){
   if(a==fix||b==fix)continue;
   int c=6-fix-a-b;
   for(unsigned a0:low)for(unsigned b0:low){
    unsigned rr[4]{};
    rr[fix]=fixed;rr[a]=a0^(a==3?par:0);rr[b]=b0^(b==3?par:0);
    rr[c]=rr[fix]^rr[a]^rr[b];
    if(costs[a0]+costs[b0]+costs[rr[c]^(c==3?par:0)]>12)continue;
    local++;
    unsigned T[21];
    for(int i=0;i<21;i++){
     int p=(rr[0]^rr[1])>>i&1,q=(rr[0]^rr[2])>>i&1;
     T[i]=(S[i]<<1)|p|(q<<6);
    }
    bool ok=true;
    for(int y=1;y<128;y++){
     int A=0,B=0;
     for(int t:sites)A+=chi(y,t);
     for(int t:T)B+=chi(y,t);
     if(std::abs(A)+std::abs(B)>11){ok=false;break;}
    }
    if(ok)hits++;
   }
  }
  printf("clean slice %d candidate tuples %llu unsigned survivors %llu\n",fix,(unsigned long long)local,(unsigned long long)hits);
  joined+=local;feasible+=hits;
 }
 for(int i=0;i<=12;i++)if(all[i])printf("cost %d rows %llu\n",i,(unsigned long long)all[i]);
 printf("summed signed tuples %llu unsigned survivors %llu\n",(unsigned long long)joined,(unsigned long long)feasible);
}
