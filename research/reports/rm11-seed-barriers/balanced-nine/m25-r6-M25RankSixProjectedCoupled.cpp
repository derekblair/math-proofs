#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using U128=__uint128_t;
using V=array<int,64>;
int C(int x,int y){return popcount(unsigned(x&y))%2?-1:1;}
int S(int a){for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0;}
struct Opt{int k,q,v;};
int main(int ac,char**av){
 assert(ac==7);
 const int k=atoi(av[1]),q=atoi(av[2]),p=atoi(av[3]),a=atoi(av[4]),z=atoi(av[5]),h=atoi(av[6]),e=1-2*h;
 assert(k<=18&&q<=6&&p>=0&&p<=k&&a>=0&&a<=min(p,q)&&q-a<=k-p&&1<=z&&z<128&&h>=0&&h<=1);
 array<int,64> F{};
 array<int,128> A{};
 char buf[8];assert(scanf("%7s",buf)==1);
 for(int&f:F)assert(scanf("%d",&f)==1);
 for(int i=0;i<64;i++)assert(scanf("%d",&A[i])==1);
 vector<int> Y;
 for(int y=0;y<128;y++)if(y<(y^z)&&(y<64||(y^z)<64))Y.push_back(y);
 int n=Y.size();assert(n==32||n==64);
 bool good[64][37][37]{};
 constexpr int off=18;
 array<U,64> allow[2]{};
 for(int i=0;i<n;i++){
  const int y=Y[i];
  for(int c=-p;c<=p;c+=2)for(int d=-(k-p);d<=k-p;d+=2){
   int s=S(A[y]-3*(c+d));
   if(!s||S(A[y^z]-3*e*(c-d))!=e*s)continue;
   good[i][c+off][d+off]=true;
   allow[1][i]|=U(1)<<(c+off);allow[0][i]|=U(1)<<(d+off);
  }
 }
 vector<V> rows[2];
 long long nodes[2]{},xorPrunes[2]{};
 bool xorGate=getenv("PROJECTED_XOR")!=nullptr;
 array<U128,7> ev{};
 for(int i=0;i<128;i++)for(int j=0;j<7;j++)if(!(i>>j&1))ev[j]|=U128(1)<<i;
 auto perm=[&](U128 x,unsigned a){
  for(;a;a&=a-1){
   int b=countr_zero(a),d=1<<b;
   x=((x&ev[b])<<d)|((x&~ev[b])>>d);
  }
  return x;
 };
 const bool coupled=getenv("PROJECTED_COUPLED")!=nullptr;
 const int first=coupled&&(p+2*a<k-p+2*(q-a))?1:0;
 long long coupledReject=0;
 for(int step=0;step<2;step++){
  const int active=first^step;
  const int K=active?p:k-p,Q=active?a:q-a;
  const auto& partner=rows[active^1];
  if(coupled&&step&&partner.empty())continue;
  const bool prefixCouple=coupled&&step&&partner.size()<=128;
  vector<array<U128,37>> partners(prefixCouple?n:0);
  if(coupled&&step){
   for(int y=0;y<n;y++){
    U fixed=0;for(const auto& r:partner)fixed|=U(1)<<(r[y]+off);
    U keep=0;
    for(int u=-K;u<=K;u+=2){
     bool some=false;for(U m=fixed;m;m&=m-1){
      int v=countr_zero(m)-off;
      if(active?good[y][u+off][v+off]:good[y][v+off][u+off]){some=true;break;}
     }
     if(some)keep|=U(1)<<(u+off);
     if(some&&prefixCouple)for(size_t j=0;j<partner.size();j++){
      int v=partner[j][y];
      if(active?good[y][u+off][v+off]:good[y][v+off][u+off])partners[y][u+off]|=U128(1)<<j;
     }
    }
    allow[active][y]&=keep;
   }
  }
  vector<int>X;
  vector<vector<Opt>>opts;
  for(int x=0;x<64;x++){
   int cap=0;
   for(int u=0;u<2;u++)if((C(x+64*u,z)==e)==bool(active))++cap;
   if(!cap||(!F[x]&&!Q))continue;
   X.push_back(x);
   opts.emplace_back();
   for(int c=0;c<=min(cap,K);c++){
    if(F[x])opts.back().push_back({c,0,F[x]*c});
    else if(c<=Q)for(int u=0;u<=c;u++)opts.back().push_back({c,c,2*u-c});
   }
  }
  vector<int> order(n);
  for(int j=0;j<n;j++)order[j]=j;
  sort(order.begin(),order.end(),[&](int i,int j){return popcount(allow[active][i])<popcount(allow[active][j]);});
  const int len=X.size();
  vector<U> table((len+1)*(K+1)*(Q+1)*n);
  auto at=[&](int i,int c,int q,int y)->U&{return table[(((i*(K+1))+c)*(Q+1)+q)*n+y];};
  for(int i=0;i<n;i++)at(len,0,0,i)=U(1)<<off;
  for(int i=len-1;i>=0;i--)for(int c=0;c<=K;c++)for(int q=0;q<=Q;q++)for(int y=0;y<n;y++){
   for(auto o:opts[i])if(o.k<=c&&o.q<=q){
    const int t=o.v*C(X[i],Y[y]);
    U u=at(i+1,c-o.k,q-o.q,y);
    at(i,c,q,y)|=t>=0?u<<t:u>>-t;
   }
  }
  vector<U128>future;
  auto atX=[&](int i,int c,int q)->U128&{return future[(((i*(K+1))+c)*(Q+1)+q)];};
  auto xorDelta=[&](int i,Opt o)->unsigned{
   assert((o.k-o.v)%2==0);
   return ((o.k&1)?X[i]:0)|(((((o.k-o.v)/2)&1)?1u:0u)<<6);
  };
  if(xorGate){
   U128 admissible=0;
   array<unsigned,64> par{};
   for(int y=0;y<n;y++)for(int v=-K;v<=K;v+=2)
    if((allow[active][y]>>(v+off))&1)par[y]|=1u<<(((K-v)/2)&1);
   for(unsigned a=0;a<128;a++){
    bool ok=true;
    for(int y=0;y<n;y++)if(!(par[y]>>(popcount(a&unsigned((Y[y]&63)|64))&1)&1)){ok=false;break;}
    if(ok)admissible|=U128(1)<<a;
   }
   future.resize((len+1)*(K+1)*(Q+1));atX(len,0,0)=admissible;
   for(int i=len-1;i>=0;i--)for(int c=0;c<=K;c++)for(int q=0;q<=Q;q++)
    for(auto o:opts[i])if(o.k<=c&&o.q<=q)atX(i,c,q)|=perm(atX(i+1,c-o.k,q-o.q),xorDelta(i,o));
  }
  set<V> seen;
  auto rec=[&](auto self,int i,int c,int q,V T,unsigned xr)->void{
   ++nodes[active];
   if(xorGate&&!(atX(i,c,q)>>xr&1)){++xorPrunes[active];return;}
   for(int y:order){
    U u=at(i,c,q,y);
    const int t=T[y];
    u=t>=0?u<<t:u>>-t;
    if(!(u&allow[active][y]))return;
   }
   if(prefixCouple&&(i>=8||i==len)&&K>=6){
    U128 candidate=~U128(0);
    for(int j=0;j<min(n,8);j++){
     int y=order[j],v=T[y];U possible=at(i,c,q,y);
     possible=(v>=0?possible<<v:possible>>-v)&allow[active][y];
     U128 goodPartner=0;
     for(;possible;possible&=possible-1)goodPartner|=partners[y][countr_zero(possible)];
     candidate&=goodPartner;
     if(!candidate){++coupledReject;return;}
    }
   }
   if(i==len){
    assert(!c&&!q);
    seen.insert(T);
    return;
   }
   for(auto o:opts[i]){
    if(o.k>c||o.q>q)continue;
    V U=T;
    for(int y=0;y<n;y++)U[y]+=o.v*C(X[i],Y[y]);
    self(self,i+1,c-o.k,q-o.q,U,xr^xorDelta(i,o));
   }
  };
  rec(rec,0,K,Q,{},0);
  rows[active].assign(seen.begin(),seen.end());
 }
 set<array<int,3>> zeroReach,optsZero,goals;
 bool filter=getenv("FILTER_ZERO") && z<64;
 if(filter){
  for(int u=-p;u<=p;u+=2)for(int v=-(k-p);v<=k-p;v+=2){
   if((u+v-2)%4||(e*(u-v)-2)%4)continue;
   int ss=S(-3*(u+v));
   if(ss && S(-3*e*(u-v))==e*ss)optsZero.insert({u*u,v*v,ss*u});
  }
  for(auto q:optsZero)assert((q==array<int,3>{4,0,-2}||q==array<int,3>{4,16,2}||q==array<int,3>{36,0,6}));
  int m=32;
  bool B=optsZero.contains({4,0,-2}),D=optsZero.contains({4,16,2}),E=optsZero.contains({36,0,6});
  for(int x=0;x<=m;x++)if(E||!x)for(int y=0;y<=m-x;y++)if((D||!y)&&(B||x+y==m))
   zeroReach.insert({4*m+32*x,16*y,-2*m+8*x+4*y});
 }
 long long total=0,fullPins=0,mass=0,valid=0,accept=0;
 bool indexed=getenv("INDEX_JOIN") && rows[0].size()>=64;
 // A fixed set of broadly spread frequency indices gives a cheap choice
 // of posting list; the complete scalar predicate is always rechecked.
 vector<int> ix;
 for(int y=0;y<n;y+=4)ix.push_back(y);
 vector<array<vector<unsigned>,37>> post(indexed?ix.size():0);
 vector<array<size_t,37>> cnt(indexed?ix.size():0);
 if(indexed)for(size_t t=0;t<ix.size();t++){
  int y=ix[t];
  for(unsigned i=0;i<rows[0].size();i++)post[t][rows[0][i][y]+off].push_back(i);
  for(int u=0;u<37;u++)for(int v=0;v<37;v++)if(good[y][u][v])cnt[t][u]+=post[t][v].size();
 }
 auto visit=[&](const V&u,const V&v){
  for(int y=0;y<n;y++)if(!good[y][u[y]+off][v[y]+off])return;
  {
   ++total;
   if(z==64){
    V w{},qbits{};
    int sc=0;
    for(int y=0;y<64;y++){
     const int s=S(A[y]-3*(u[y]+v[y]));
     assert(s!=0);
     w[y]=s;qbits[y]=s<0;sc+=s*u[y];
    }
    if(sc!=8*p)return;
    ++mass;
    for(int bit=1;bit<64;bit*=2)for(int y=0;y<64;y++)if(y&bit)qbits[y]^=qbits[y^bit];
    bool quad=true;
    for(int y=0;y<64;y++)if(popcount(unsigned(y))>2&&qbits[y])quad=false;
    if(!quad)return;
    auto H=[](V& a){
     for(int bit=1;bit<64;bit*=2)for(int x=0;x<64;x++)if(!(x&bit)){
      int a0=a[x],a1=a[x|bit];a[x]=a0+a1;a[x|bit]=a0-a1;
     }
    };
    V active=u,inactive=v;H(active);H(inactive);H(w);
    bool pins=true;
    for(int x=0;x<64;x++){
     assert(active[x]%64==0&&inactive[x]%64==0);
     assert(abs(active[x])<=64&&abs(inactive[x])<=64);
     // Nondegenerate quadratic phase on the quotient: a bent six-cube,
     // and at its occupied active sites the phase sign is prescribed.
     if(abs(w[x])!=8 || (active[x] && w[x]!=active[x]/8))pins=false;
    }
    if(!pins)return;
    ++fullPins;
    if(getenv("PRINT_PINS")){
     printf("pin %d %d %d",k,z,h);
     for(int x=0;x<64;x++)if(active[x])printf(" %d:%d",x+64*h,active[x]/64);
     for(int x=0;x<64;x++)if(inactive[x])printf(" %d:%d",x+64*(1-h),inactive[x]/64);
     puts("");
    }
   }
   if(filter||getenv("PRINT_MOMENTS")){
    int ec=0,ed=0,sc=0,xc=0,xd=0;
    for(int y=0;y<n;y++){
     const int a=A[Y[y]],b=A[Y[y]^z];
     const int s=S(a-3*(u[y]+v[y]));
     ec+=u[y]*u[y];ed+=v[y]*v[y];sc+=s*u[y];
     xc+=(a+e*b)*u[y];xd+=(a-e*b)*v[y];
    }
    if(filter){
     if(xc!=128*(p-a)||xd!=128*(k-p-q+a))return;
     ++valid;
     if(ec>64*p||ed>64*(k-p))return;
     array<int,3> g{64*p-ec,64*(k-p)-ed,8*p-sc};
     goals.insert(g);
     if(!zeroReach.contains(g))return;
     ++accept;
     printf("seed");
    }else printf("mom %d %d %d %d %d",ec,ed,sc,xc,xd);
    for(int j=0;j<n;j++)printf(" %d",u[j]);
    for(int j=0;j<n;j++)printf(" %d",v[j]);
    puts("");
   }
  }
 };
 const size_t nv=rows[0].size(),dw=(nv+63)/64;
 const bool useDense=getenv("PROJECTED_POSTINGS")&&indexed&&nv<=500000&&nv*rows[1].size()>=100000;
 vector<U> dense;
 vector<array<size_t,37>> density;
 if(useDense){
  dense.resize(size_t(n)*(p+1)*dw);
  density.resize(n);
  for(int y=0;y<n;y++){
   vector<U> exact(37*dw);
   for(unsigned i=0;i<nv;i++)exact[(rows[0][i][y]+off)*dw+i/64]|=U(1)<<(i%64);
   for(int c=-p;c<=p;c+=2){
    U* dst=dense.data()+(size_t(y)*(p+1)+(c+p)/2)*dw;
    for(int d=0;d<37;d++)if(good[y][c+off][d])
     for(size_t w=0;w<dw;w++)dst[w]|=exact[d*dw+w];
    for(size_t w=0;w<dw;w++)density[y][c+off]+=std::popcount(dst[w]);
   }
  }
 }
 unsigned long long denseRows=0,densePairs=0;
 unsigned long long screened=0;
 vector<unsigned> ids;
 for(const auto&u:rows[1]){
  size_t tBest=0, cap=rows[0].size();
  if(indexed)for(size_t t=0;t<ix.size();t++){
    size_t c=cnt[t][u[ix[t]]+off];
    if(c<cap){cap=c;tBest=t;}
  }
  if(useDense&&cap>2*dw){
   array<int,64> ord{};
   for(int y=0;y<n;y++)ord[y]=y;
   const int sel=min(n,8);
   partial_sort(ord.begin(),ord.begin()+sel,ord.begin()+n,[&](int a,int b){
      return density[a][u[a]+off]<density[b][u[b]+off];
   });
   array<const U*,8> masks{};
   for(int t=0;t<sel;t++){
    int y=ord[t];masks[t]=dense.data()+(size_t(y)*(p+1)+(u[y]+p)/2)*dw;
   }
   ++denseRows;
   for(size_t w=0;w<dw;w++){
    U bits=masks[0][w];
    for(int t=1;t<sel&&bits;t++)bits&=masks[t][w];
    for(;bits;bits&=bits-1){unsigned i=w*64+countr_zero(bits);assert(i<nv);++densePairs;visit(u,rows[0][i]);}
   }
   continue;
  }
  screened+=cap;
  if(cap==rows[0].size()){
   for(const auto&v:rows[0])visit(u,v);
  }else if(cap){
   const int y=ix[tBest];
   ids.clear();
   for(int v=0;v<37;v++)if(good[y][u[y]+off][v])ids.insert(ids.end(),post[tBest][v].begin(),post[tBest][v].end());
   assert(ids.size()==cap);
   sort(ids.begin(),ids.end());
   for(unsigned i:ids)visit(u,rows[0][i]);
  }
 }
 if(useDense)fprintf(stderr,"dense queries %llu candidate pairs %llu\n",denseRows,densePairs);
 if(indexed)fprintf(stderr,"indexed screened %llu of %llu\n",screened,(unsigned long long)rows[0].size()*rows[1].size());
 printf("%d %d %d %d %d %d nodes %lld %lld banks %zu %zu joins %lld\n",
        k,q,p,a,z,h,nodes[1],nodes[0],rows[1].size(),rows[0].size(),total);
 if(filter){
  int mc=0,md=0;
  for(auto g:goals){mc=max(mc,g[0]);md=max(md,g[1]);}
  long long bounded=0;
  for(auto g:zeroReach)bounded+=g[0]<=mc&&g[1]<=md;
  printf("filter %lld %lld %zu %lld %lld\n",total,valid,goals.size(),bounded,accept);
 }
 if(coupled)fprintf(stderr,"projected coupled rejects %lld first-active %d\n",coupledReject,first);
 if(xorGate)fprintf(stderr,"projected XOR rejects %lld %lld\n",xorPrunes[1],xorPrunes[0]);
 if(z==64)printf("transverse-mass %lld transverse-pins %lld\n",mass,fullPins);
}
