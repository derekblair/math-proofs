#include <array>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using U=uint64_t;
static std::array<int,64> c{};
static std::array<U,64> a{};
static std::array<U,64> census{};
static int target;
int pop(U& x){int b=__builtin_ctzll(x);x&=x-1;return b;}
bool p6(int u,int v,int d,U seen){
 if(d==1)return bool(a[u]>>v&1);
 U nz=a[u]&~seen;
 while(nz){
  int s=pop(nz);
  if(p6(s,v,d-1,seen|(1ull<<s)))return true;
 }
 return false;
}
void check(int n,int d,U live){
 census[d]++;
 if(d==target)return;
 while(live){
  int x=pop(live);
  U choices=live;
  while(choices){
   int y=pop(choices);
   if(a[x]&a[y])continue;
   if(p6(x,y,6,(1ull<<x)|(1ull<<y)))continue;
   a[n]=(1ull<<x)|(1ull<<y);a[x]|=1ull<<n;a[y]|=1ull<<n;
   c[n]=2;c[x]--;c[y]--;
   U now=0;
   for(int i=0;i<=n;i++)if(c[i])now|=1ull<<i;
   check(n+1,d+1,now);
   c[x]++;c[y]++;
   a[x]^=1ull<<n;a[y]^=1ull<<n;
  }
 }
}
void part(int w,int lo,int n){
 if(!w){a.fill(0);check(n,0,(1ull<<n)-1);return;}
 for(int i=lo;i<=w;i++){c[n]=i;part(w-i,i,n+1);}
}
int main(int argc,char**argv){
 int w=argc>1?atoi(argv[1]):6;
 target=argc>2?atoi(argv[2]):12;
 if(w<1||target<1||w+target>=63)abort();
 part(w,1,0);
 for(int i=0;i<=target;i++)printf("%d %llu\n",i,(unsigned long long)census[i]);
}
