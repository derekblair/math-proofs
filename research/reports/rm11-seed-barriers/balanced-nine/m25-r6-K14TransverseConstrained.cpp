#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint64_t;
using V=std::array<int,64>;
int S(int a){for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0;}
int C(int x,int y){return std::popcount(unsigned(x&y))%2?-1:1;}
void H(V& a){for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(!(x&b)){
 int g=a[x], h=a[x|b];a[x]=g+h;a[x|b]=g-h;}}
int main(int ac,char**av){
 assert(ac==7);
 int p=atoi(av[1]),active=atoi(av[2]),lo=atoi(av[3]),hi=atoi(av[4]),K=atoi(av[6]);
 assert(K==14&&(active==0||active==1)&&0<=lo&&hi>=lo);
 assert(p==3||p==5||p==7||p==9||p==11);
 const int fixedCount=active?p:K-p,freeCount=K-fixedCount;
 FILE* bank=fopen(av[5],"r");assert(bank);
 char lab[16];assert(scanf("%15s",lab)==1);
 V F{},A{};U support=0;std::array<U,64> pos{};
 for(int x=0;x<64;x++){assert(scanf("%d",&F[x])==1);assert(abs(F[x])<=1);
  if(!F[x])continue;support|=U(1)<<x;
  for(int y=0;y<64;y++)if(F[x]*C(x,y)==1)pos[y]|=U(1)<<x;}
 for(int& a:A)assert(scanf("%d",&a)==1);
 unsigned long long nodes=0,joins=0,mass=0,pins=0;
 for(int id=0;id<hi;id++){
  V v{};for(int& b:v)assert(fscanf(bank,"%d",&b)==1);
  if(id<lo)continue;
  std::array<unsigned,64> ok{};
  V back=v;H(back);int count=0;
  for(int x=0;x<64;x++)if(back[x]){assert(back[x]==64*F[x]&&F[x]);count++;}
  assert(count==fixedCount);
  for(int y=0;y<64;y++)for(int j=0;j<=freeCount;j++){
   int f=2*j-freeCount,c=active?v[y]:f,d=active?f:v[y],s=S(A[y]-3*(c+d));
   if(s&&S(-3*(c-d))==s)ok[y]|=1u<<j;}
  auto dfs=[&](auto rec,U yes,U undecided)->void{
   ++nodes;
   int need=0,score=0;U pick=0;
   while(true){
    need=freeCount-std::popcount(yes);
    int left=std::popcount(undecided);
    if(need<0||need>left)return;
    if(!need||need==left){if(need)yes|=undecided;undecided=0;break;}
    U add=0,del=0;pick=0;score=0;
    for(int y=0;y<64;y++){
     U a=undecided&pos[y], b=undecided^a;
     int m=std::popcount(a),j=std::popcount(yes&pos[y]);
     int low=std::max(0,need-(left-m)),high=std::min(need,m);
     unsigned opts=ok[y] & (((1u<<(j+high+1))-1) ^ ((1u<<(j+low))-1));
     if(!opts)return;
     int mn=std::countr_zero(opts)-j,mx=31-std::countl_zero(opts)-j;
     if(!mx)del|=a;
     if(mn==m)add|=a;
     if(mn==need)del|=b;
     if(mx==need-(left-m))add|=b;
     int ranks=high-low+1, s=100*(ranks-std::popcount(opts))/ranks;
     if(s>score){score=s;pick=m<left-m?a:b;}
    }
    if(add&del)return;
    if(!(add|del))break;
    yes|=add;undecided&=~(add|del);
   }
   if(undecided){
    if(!pick)pick=undecided;
    U bit=pick&-pick;
    rec(rec,yes,undecided^bit);rec(rec,yes|bit,undecided^bit);return;
   }
   V w{},qb{};int sum=0;
   for(int y=0;y<64;y++){
    int j=std::popcount(yes&pos[y]);if(!(ok[y]&(1u<<j)))return;
    int f=2*j-freeCount,c=active?v[y]:f,d=active?f:v[y];
    w[y]=S(A[y]-3*(c+d));assert(w[y]);
    qb[y]=w[y]<0;sum+=c*w[y];
   }
   joins++;if(sum!=8*p)return;
   mass++;
   for(int b=1;b<64;b*=2)for(int y=0;y<64;y++)if(y&b)qb[y]^=qb[y^b];
   for(int y=0;y<64;y++)if(std::popcount(unsigned(y))>2&&qb[y])return;
   H(w);for(int x=0;x<64;x++)if(abs(w[x])!=8||((active?bool(back[x]):bool(yes>>x&1))&&w[x]!=8*F[x]))return;
   pins++;printf("pin 14 64 0");
   for(int x=0;x<64;x++)if(active?bool(back[x]):bool(yes>>x&1))printf(" %d:%d",x,F[x]);
   for(int x=0;x<64;x++)if(active?bool(yes>>x&1):bool(back[x]))printf(" %d:%d",x+64,F[x]);
   puts("");
  };
  dfs(dfs,0,support);
  if((id-lo)%16==15)fprintf(stderr,"progress %d %llu %llu %llu %llu\n",id+1,nodes,joins,mass,pins);
 }
 printf("exact-shard %d %d %d nodes %llu joins %llu mass %llu pins %llu\n",p,lo,hi,nodes,joins,mass,pins);
}
