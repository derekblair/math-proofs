#include <bit>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cassert>
using U=unsigned __int128;
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(x>>64);}
int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll(x>>64);}
constexpr int n=68,r=15; const U all=(U(1)<<n)-1;
int acts[4]={1,4,16,13};
int mul(int a,int b){return 4*((a/4+acts[a%4]*(b/4))%17)+(a+b)%4;}
U rot(U x,int i){U r=0;for(;x;x&=x-1)r|=U(1)<<mul(i,ctz(x));return r;}
int neg(int a){for(int b=0;b<n;b++)if(mul(a,b)==0)return b;assert(0);}

std::vector<U> W,V;
U N[68];int threshold; size_t nodes;
struct Candidate{U x;int slack,need;};
bool solve(U A,U B){
 ++nodes;
 if(nodes%1000000==0)fprintf(stderr,"nodes %zu\n",nodes);
 if(nodes>=60000000)return false;
 while(true){
  for(U H=A^1;H;H&=H-1){
   int h=ctz(H);
   for(int i=1;i<n;i++){
    int j=mul(h,i);
    if(!((A|B)>>i&1)||!((A|B)>>j&1))break;
    int x=A>>i&1,y=A>>j&1;
    if(x<y)return false;
    if(x>y)break;
   }
  }
  const int have=pop(A);if(have>r)return false;
  U Q=all&~(A|B),add=0;
  if(have+pop(Q)<r)return false;if(have==r){B|=Q;Q=0;}
  if(have+pop(Q)==r)add|=Q;
  Candidate pick{0,100,0};int excess=0;
  auto check=[&](U c,int need){
   U x=c&Q;int f=pop(x);
   if(f<need)return false;
   if(need<=0)return true;
   if(f==need)add|=x;
   if(f-need<pick.slack||(f-need==pick.slack&&need>pick.need))pick={x,f-need,need};
   return true;
  };
  for(size_t i=0;i<W.size();++i){
   if(i%n==0)excess=0;
   U w=W[i];
   int z=pop(w&A),k=3-z;excess+=std::max(0,-k);
   if(excess>6||!check(w,k))return false;
  }
  for(int i=0;i<n;i++)if(!(A>>i&1)){
   int k=threshold-pop(N[i]&A);
   if(k<=0)continue;
   if(B>>i&1){if(!check(N[i],k))return false;}
   else{
    U a=N[i]&Q;
    if(pop(a)<k)add|=U(1)<<i;
    else {if(!check(a|(U(1)<<i),1))return false;}
   }
  }
  if(add){A|=add;continue;}
  if(have==r){printf("SAT %llu %llu\n",(uint64_t)(A>>64),(uint64_t)A);return true;}
  if(!pick.x)pick.x=Q;
  U C=pick.x;
  // Represent any viable completion by its first selected element of C.
  while(C){
   U x=C&-C;C^=x;
   if(solve(A|x,B))return true;
   B|=x;
  }
  return false;
 }
}
int main(){
 const uint64_t S=MASK;
#if MASK == 444744226ULL
 const U raw[][2]={{0,300554305945736ULL},{0,4808483319087112ULL},{0,9315217267902625ULL},{0,1177376105546ULL},{0,36618707094602762ULL},{0,1212533785736ULL},{0,571821763220552ULL},{0,146386372490691586ULL},{0,36618707564496010ULL},{0,144548552561936417ULL},{0,9008858597237826ULL},{0,4803879323828360ULL},{0,4804153931210888ULL},{0,36618226058265610ULL},{0,4808200119681544ULL},{0,9315767023716481ULL},{0,1211476821128ULL},{0,300241108877832ULL},{0,564161228850248ULL},{0,36618226058396682ULL}};
#elif MASK == 444793392ULL
 const U raw[][2]={{0,8877843174470ULL},{0,18773526496258ULL},{0,300240045400074ULL},{0,9016550749310274ULL},{0,38580763863605258ULL},{0,76968064511418881ULL},{0,36328968344887306ULL},{0,74614250701627402ULL},{0,18025398467104070ULL},{0,76937278187930113ULL},{0,9015999927029058ULL},{0,74714306192646665ULL},{0,8869391764550ULL},{0,9019299593208898ULL},{0,300381643079842ULL},{0,300248368988170ULL},{0,216544438659352578ULL},{0,300248503205890ULL},{0,38654722915213322ULL},{0,290517394715111949ULL}};
#elif MASK == 2329420832ULL
 const U raw[][2]={{0,9569212711054ULL},{0,564470652092610ULL},{0,566704024600770ULL},{0,764530540702ULL},{0,564195840311490ULL},{0,231955972230ULL},{0,8934029263302ULL},{0,214775054478ULL},{0,1331534577794ULL},{0,73305480328ULL},{0,35260356220424ULL},{0,35283710968841ULL},{0,36592855420321986ULL},{0,215314022406ULL},{0,35268950774792ULL},{0,215045193878ULL},{0,146057674950ULL},{0,146057412822ULL},{0,35259819875336ULL},{0,1245837344978ULL}};
#else
#error Unknown mask
#endif
 U base=0,used=1;
 int j=0;for(int i=1;i<n;i++)if(!(used>>i&1)){
  U V=(U(1)<<i)|(U(1)<<neg(i));used|=V;++j;
  if(S>>j&1)base|=V;
 }
 threshold=pop(base)-11;
 for(auto& h:raw){U w=(h[0]<<64)|h[1];for(int i=0;i<n;i++)W.push_back(rot(w,i));}
 for(int i=0;i<n;i++)N[i]=rot(base,i);
 for(U w:W){assert(pop(w)==14);for(U T=w;T;T&=T-1)assert(!(N[ctz(T)]&w));}
 bool x=solve(1,0);printf("solved nodes=%zu, SAT=%d\n",nodes,x);
 if(nodes>=60000000&&!x)return 2;
 if(x)return 1;
 return 0;
}
