#include <bit>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cassert>
using U=unsigned __int128;
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(x>>64);}
int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll(x>>64);}
constexpr int n=69,r=16; const U all=(U(1)<<n)-1;
U rot(U x,int i){return i?((x<<i)|(x>>(n-i)))&all:x;}
std::vector<U> W,V;
U N[69]; size_t nodes;
struct Candidate{U x;int slack,need;};
bool solve(U A,U B){
 ++nodes;
 if(nodes%1000000==0)fprintf(stderr,"nodes %zu\n",nodes);
 if(nodes>=60000000)return false;
 while(true){
  for(U H=A^1;H;H&=H-1){
   int h=ctz(H);
   for(int i=1;i<n;i++){
    int j=(i+h)%n;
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
   if(excess>17||!check(w,k))return false;
  }
  for(int i=0;i<n;i++)if(!(A>>i&1)){
   int k=3-pop(N[i]&A);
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
#if MASK == 2668576
 const U raw[][2]={{0,11192819123851ULL},{0,102323368232711ULL},{0,1736150867771851009ULL},{0,76763950499281ULL},{0,30906652034327ULL},{0,31971803727685ULL},{0,716340415498177ULL},{0,102323368232215ULL},{0,19190988670045ULL},{0,31971804709981ULL},{0,123626608133213ULL},{0,213168890594769ULL},{0,76763950548805ULL},{0,716340415629185ULL},{0,76763950548929ULL},{0,31971803923735ULL},{0,153527909483147ULL},{0,57552830465303ULL},{0,1157455942166905603ULL},{0,102323368298245ULL}};
#elif MASK == 419496160
 const U raw[][2]={{0,76842730931630087ULL},{0,307441292453920781ULL},{0,25897485101056025ULL},{0,112616405813170449ULL},{0,4503666211975175ULL},{0,396343198485581841ULL},{0,4514048749470465ULL},{0,614882516221857817ULL},{0,42785572463182097ULL},{0,614882499578859545ULL},{0,4802718409453587ULL},{0,108112839513739281ULL},{0,1157435553356055297ULL},{0,4802729079762947ULL},{0,6757325200032017ULL},{0,76842866223091735ULL},{0,112607643014533139ULL},{0,324400426122510363ULL},{0,40541257179598857ULL},{0,1155322855286667273ULL}};
#else
#error Unknown mask
#endif
 U base=0;
 for(int i=1;i<n;i++)if(S>>std::min(i,n-i)&1)base|=U(1)<<i;
 for(auto& h:raw){U w=(h[0]<<64)|h[1];for(int i=0;i<n;i++)W.push_back(rot(w,i));}
 for(int i=0;i<n;i++)N[i]=rot(base,i);
 for(U w:W){assert(pop(w)==14);for(U T=w;T;T&=T-1)assert(!(N[ctz(T)]&w));}
 bool x=solve(1,0);printf("solved nodes=%zu, SAT=%d\n",nodes,x);
 if(nodes>=60000000&&!x)return 2;
 if(x)return 1;
 return 0;
}
