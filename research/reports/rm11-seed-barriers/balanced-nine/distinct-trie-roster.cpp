#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <map>
#include <vector>
using U=uint32_t;
U bit(int x){return U(1)<<x;}
int pc(U x){return std::popcount(x);}
struct Plane{U p,n;};
struct Join{U p,m;};
static std::array<U,32> chars(){
 std::array<U,32> out{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(pc(unsigned(x&y))&1)out[y]|=bit(x);
 return out;
}
static auto C=chars();
int ws(U s,U n,int y){return pc(s)-2*pc(s&(n^C[y]));}
Plane plane(U s,U n){
 Plane p{};
 for(int y=0;y<32;y++){
  int w=(ws(s,n,y)%3+3)%3;
  if(w==1)p.p|=bit(y);
  if(w==2)p.n|=bit(y);
 }
 return p;
}
U supp(Plane p){return p.p|p.n;}
Join join(Plane A,Plane B){
 U S=supp(A)|supp(B);
 return {S&~((A.p&B.n)|(A.n&B.p)),S&~((A.p&B.p)|(A.n&B.n))};
}
int zcost(U s,Join a,Join b){
 auto one=[&](U l,U r){
  U z=~s;
  return 4*pc(z)-4*(pc(z&l)+pc(z&r))+6*pc(z&l&r)+2*(pc(s&l)+pc(s&r))-3*pc(s&l&r);
 };
 return one(a.p,b.p)+one(a.m,b.m);
}
int scalar(U S,U N,U A,U to,U tm,U ts,U D,U dn){
 int z=0;
 for(int y=0;y<32;y++)for(int q=0;q<4;q++){
  int v[4]={ws(A,to,y),ws(A,tm,y),ws(A,ts,y),ws(D,dn,y)};
  int d=0;
  for(int i=0;i<4;i++)d+=(1-2*(pc(unsigned(q&i))&1))*v[i];
  int u=ws(S,N,y);z+=(u+d)%3==0;z+=(u-d)%3==0;
 }
 return z;
}
struct Signed{U n;Plane x;};
std::vector<Signed> gauge(U S){
 std::vector<Signed> a;for(U n=S;;n=(n-1)&S){if(pc(n)<=2)a.push_back({n,plane(S,n)});if(!n)break;}assert(a.size()==16);return a;
}

struct Odd{U sites,neg,signedMask;std::array<U,3> m;};
struct Trie{
 struct Node{std::array<int,2> c{-1,-1};std::vector<int> claims;};
 std::vector<Node> T{{}};
 void add(U mask,int id){
  int n=0;
  for(int y=31;y>=0;y--){
   int b=(mask>>y)&1;
   if(T[n].c[b]<0){T[n].c[b]=T.size();T.emplace_back();}
   n=T[n].c[b];
  }
  T[n].claims.push_back(id);
 }
 template<class F>void search(U ideal,U one,U two,int k,F &use){
  auto go=[&](auto&&self,int n,int y,int cost)->void{
   if(cost<0||n<0)return;
   if(y<0){
    for(int i:T[n].claims)use(i);
    return;
   }
   int b=(ideal>>y)&1;
   self(self,T[n].c[b],y-1,cost);
   self(self,T[n].c[1-b],y-1,cost-int((one>>y)&1)-2*int((two>>y)&1));
  };
  go(go,0,31,k);
 }
};
int main(int argc,char**argv){
 assert(argc==5);
 U S=std::strtoul(argv[1],nullptr,16),N=std::strtoul(argv[2],nullptr,16);
 U A=std::strtoul(argv[3],nullptr,16),AN=std::strtoul(argv[4],nullptr,16);
 U u=supp(plane(S,N)),a=supp(plane(A,AN)),z=~u;
 std::vector<Odd> rows;
 Trie tr;
 int aw[32]{};for(int y=0;y<32;y++)aw[y]=ws(A,0,y);
 U forbid[3][3]{};
 U single[3]{};
 for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int y=1;y<32;y++){
  bool pass=false;
  for(int d=-6;d<=6;d+=2){
   int x=aw[y],v=4*b-3,w=4*c-3;
   int k=std::max(std::abs(x+v)+std::abs(w+d),std::abs(x-v)+std::abs(w-d));
   pass|=k<=11-std::abs(ws(S,0,y));
  }
  if(!pass)forbid[b][c]|=bit(y);
 }
 for(int b=0;b<3;b++)single[b]=forbid[b][0]&forbid[b][1]&forbid[b][2];
 for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int c=b+1;c<32;c++)for(int d=c+1;d<32;d++){
  int e=a^b^c^d;if(e<=d)continue;
  U X=bit(a)|bit(b)|bit(c)|bit(d)|bit(e);
  if(X==A)continue;
  Odd row{};row.sites=X;
  for(int y=0;y<32;y++)row.m[(ws(X,0,y)+3)/4]|=bit(y);
  U rej=0;for(int b=0;b<3;b++)rej|=row.m[b]&single[b];
  if(rej)continue;
  for(auto sig:gauge(X)){
   row.neg=sig.n;row.signedMask=supp(sig.x);
   tr.add(row.signedMask,rows.size());rows.push_back(row);
  }
 }
 uint64_t sumSign=0,sumBoth=0;unsigned qb=0,qLive=0,mx=0;
 for(size_t i=0;i<rows.size();i++){
  auto&B=rows[i]; U b=B.signedMask;
  U both=a&b,diff=a^b,none=~(a|b);
  int base=2*pc(diff&u)+pc(both&u);
  if(base>12)continue;
  qb++;
  U one=u&both,two=(z&(a|b))|(u&none);
  U F[3]{};
  for(int c=0;c<3;c++)for(int b=0;b<3;b++)F[c]|=forbid[b][c]&B.m[b];
  unsigned si=0,bi=0;
  auto use=[&](int j){
   const auto&R=rows[j];
   if(R.sites==B.sites||size_t(j)<=i)return;
   si++;
   if((F[0]&R.m[0])|(F[1]&R.m[1])|(F[2]&R.m[2]))return;
   bi++;
   if(std::getenv("DUMP"))printf("candidate %08x %08x %08x %08x %08x %08x\n",A,AN,B.sites,B.neg,R.sites,R.neg);
  };
  tr.search(both,one,two,12-base,use);
  if(qb%1009==1){
   unsigned sref=0,bref=0;
   for(const auto&R:rows){
    if(&R<=&B)continue;
    if(R.sites==B.sites)continue;
    U c=R.signedMask,t=a&b&c,w=((a&b)|(a&c)|(b&c))^t,o=(a^b^c)^t;
    if(2*pc(w)+2*pc(o&u)+pc(t&u)>12)continue;
    sref++;
    if((F[0]&R.m[0])|(F[1]&R.m[1])|(F[2]&R.m[2]))continue;
    bref++;
   }
   assert(si==sref&&bi==bref);
  }
  sumSign+=si;sumBoth+=bi;qLive+=bi!=0;mx=std::max(mx,bi);
 }
 printf("A %08x sign %08x odd records %zu trie nodes %zu sampled budget-live second %u third sign %llu both %llu nonempty %u max %u\n",
 A,AN,rows.size(),tr.T.size(),qb,(unsigned long long)sumSign,(unsigned long long)sumBoth,qLive,mx);
}
