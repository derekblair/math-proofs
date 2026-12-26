#include <fstream>
#include <sstream>
#include <string>
#include <iostream>
#include <iterator>
#define main FixedZerosOneCase
#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <numeric>
using namespace std;
using V=array<int,128>;
using U=__uint128_t;
using W=array<U,7>;
int chi(int x,int y){return __builtin_parity(unsigned(x&y))?-1:1;}
int sig(int v){for(int p:{6,-2,-10,-18}){if(v==p)return 1;if(v==-p)return -1;}return 0;}
void H(V&v){for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(!(y&b)){int u=v[y],w=v[y|b];v[y]=u+w;v[y|b]=u-w;}}
int polar_rank(V q){
 for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(y&b)q[y]^=q[y^b];
 for(int y=0;y<128;y++)if(popcount(unsigned(y))>2&&q[y])return -1;
 array<int,7>R{};int rank=0;
 for(int i=0;i<7;i++){
  int z=0;for(int j=0;j<7;j++)if(i!=j)z|=q[(1<<i)|(1<<j)]<<j;
  while(z){int a=countr_zero(unsigned(z));if(R[a])z^=R[a];else{R[a]=z;++rank;break;}}
 }
 return rank;
}

struct Row{array<unsigned char,6>x{};unsigned char neg=0,q=0;uint32_t hi=0;};
static_assert(sizeof(Row)==12);
int main(int ac,char**av){
 assert(ac==8);
 const int dim=atoi(av[1]),n=1<<dim,K=atoi(av[2]),budget=atoi(av[3]),sh=atoi(av[4]),mod=atoi(av[5]);
 const int fixedQuota=atoi(av[7]),k=K-fixedQuota;
 assert(2<=fixedQuota&&fixedQuota<=6);
 assert(dim==6&&K==12&&budget==18&&mod>0&&128%mod==0&&0<=sh&&sh<mod);
 V F{},A{};char buf[8];assert(scanf("%7s",buf)==1);
 for(int x=0;x<n;x++)assert(scanf("%d",&F[x])==1);
 for(int x=n;x<128;x++)F[x]=F[x&(n-1)];
 for(int y=0;y<n;y++)assert(scanf("%d",&A[y])==1);
 V verify=F;H(verify);assert(A==verify);
 const char* auditPool=getenv("AUDIT_MOVABLE_POOL");
 if(auditPool){for(int i=0;i<128;i++)assert(auditPool[i]=='0'||(auditPool[i]=='1'&&F[i]));assert(!auditPool[128]);assert(!getenv("CANONICAL_SHEAR"));}
 V fixed{};
 for(int i=0;i<fixedQuota;i++){int x,s;assert(scanf("%d%d",&x,&s)==2&&0<=x&&x<128&&!fixed[x]&&!F[x]&&abs(s)==1);fixed[x]=s;}
 if((A[0]-K)&1){puts("terminal 0 0 0 0 0 0 0");return 0;}
 assert(6<=dim&&dim<=7&&(budget==8||budget==10||budget==12||budget==18));
 vector<int> sp;
 for(int x=0;x<n;x++)if(A[x]%3)sp.push_back(x);
 V coord{},M{};
 bool old[128]{true};
 int span=1;
 vector<int>B0;
 for(int x:sp)if(!old[x]){
  B0.push_back(x);
  for(int i=0;i<span;i++){coord[i+span]=coord[i]^x;old[coord[i+span]]=true;}
  span*=2;
 }
 assert(span==n&&int(B0.size())==dim);
 static vector<V> commonG;
 static V commonF=F,commonA=A;assert(commonF==F&&commonA==A);
 vector<V> G;
 auto positions=[&](auto self,int i)->void{
  if(i==dim){
   for(int x=0;x<n;x++)if(A[coord[x]]!=A[M[x]])return;
   V inv{},dual{};
   for(int y=0;y<n;y++){
    int t=0;for(int j=0;j<dim;j++)if(chi(y,M[1<<j])<0)t|=1<<j;
    inv[t]=y;
   }
   for(int x=0;x<128;x++){
    int t=0;for(int j=0;j<dim;j++)if(chi(x,B0[j])<0)t|=1<<j;
    dual[x]=inv[t]|(x&~(n-1));assert(F[x]==F[dual[x]]);
   }
   commonG.push_back(dual);return;
  }
  int d=1<<i;
  for(int x:sp)if(A[x]==A[B0[i]]&&find(M.begin(),M.begin()+d,x)==M.begin()+d){
   for(int j=0;j<d;j++)M[d+j]=x^M[j];
   self(self,i+1);
  }
 };
 if(commonG.empty())positions(positions,0);
 for(auto& g:commonG){
   bool same=true;
   for(int x=0;x<128;x++)if(fixed[x]!=fixed[g[x]]||(auditPool&&g[x]!=x)){same=false;break;}
   if(same)G.push_back(g);
 }
 fprintf(stderr,"stabilizer %zu\n",G.size());
 assert(!G.empty());
 const int qmask=atoi(av[6]);assert(qmask==1);
 assert(qmask>0&&qmask<(1<<(min(k,budget-k)+1)));
 const int qmax=bit_width(unsigned(qmask))-1,l=getenv("ORIGINAL_SPLIT")?(k+1)/2:k/2,r=k-l;
 const int u=count_if(F.begin(),F.end(),[](int f){return f!=0;});
 const int sz=count_if(A.begin(),A.end(),[](int x){return x%3!=0;}); assert(sz==8||sz==9||sz==11||sz==12||sz==13);
 assert((43-budget+20+4*budget-sz-u)%3==0);
 const int threshold=2*K-2*((43-budget+20+4*budget-sz-u)/3);
 V fixedWalsh=fixed;H(fixedWalsh);for(int y=0;y<128;y++)A[y]-=3*fixedWalsh[y];
 unsigned peakOK=0;
 for(int e=0;e<=k;e++)if(sig(A[0]-3*(k-2*e)))peakOK|=1u<<e;
 auto peakExtend=[&](int e,int d){return peakOK&(((1u<<(k-d+1))-1)<<e);};
 array<U,128>C{};vector<int>S;
 for(int x=0;x<128;x++){
  if((F[x]||qmax)&&(!auditPool||auditPool[x]=='1'))S.push_back(x);
  for(int y=0;y<128;y++)if(chi(x,y)<0)C[x]|=U(1)<<y;
 }
 array<U,13>bad{};
 for(int b=0;b<=k;b++)for(int y=0;y<128;y++)if(!sig(A[y]-3*(k-2*b)))bad[b]|=U(1)<<y;
 int target=0;
 for(int i=0;i<7;i++){int d=A[1<<i]-A[0];assert(!(d&1));if(d&2)target|=1<<i;}
 for(int y=0;y<128;y++)if(((A[y]-A[0])&3)!=2*__builtin_parity(unsigned(target&y))){puts("terminal 0 0 0 0 0 0 0");return 0;}
 auto include=[](W v,U m,int len){
  for(int i=len;i>=0;--i)v[i]=(v[i]&~m)|(i?v[i-1]&m:U(0));
  return v;
 };
 using X=array<unsigned char,6>;
 X P{};
 const W init{~U(0),0,0,0,0,0};
 long long Lcnt=0,Rcnt=0,paired=0,scalar=0,phase=0,pins=0,cap=0;
 array<vector<Row>,128> B;
 constexpr int Piv=24;
 struct Bucket{size_t words=0;vector<uint64_t> okay;vector<uint32_t> counts;};
 array<int,128> ord{};
 for(int y=0;y<128;y++)ord[y]=y;
 static constexpr int choose[7][7]={{1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1},{1,5,10,10,5,1},{1,6,15,20,15,6,1}};
 auto score=[&](int y){int t=0;for(int i=0;i<=l;i++)for(int j=0;j<=r;j++)
   if(!(bad[i+j]>>y&1))t+=choose[l][i]*choose[r][j];return t;};
 stable_sort(ord.begin()+1,ord.end(),[&](int a,int b){return score(a)<score(b);});
 assert(qmax<=6);
 // The phase of a genuine palette row is quadratic. Obtain its
 // value at 0, the seven axes and their 21 pair sums from n mod 4
 // without reconstructing any of the other Walsh coordinates.
 array<unsigned,29> lowChart{};
 array<array<int,7>,7> pos{};
 int pp=0;lowChart[pp++]=0;
 for(int i=0;i<7;i++)lowChart[pp++]=1<<i;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
  pos[i][j]=pos[j][i]=pp;
  lowChart[pp++]=(1<<i)|(1<<j);
 }
 assert(pp==29);
 constexpr uint32_t fullLow=(1u<<29)-1;
 array<uint32_t,128> lowCharacters{};
 uint32_t q0bits=0,q1bits=0;
 for(int i=0;i<29;i++){
  int y=lowChart[i];int b=A[y]-3*k;
  q0bits|=uint32_t((b&7)==2)<<i;
  q1bits|=uint32_t(((b+6)&7)==2)<<i;
  for(int x=0;x<128;x++)if(chi(x,y)<0)lowCharacters[x]|=1u<<i;
 }
 // The smaller sorted set contains the least point of the symmetric
 // difference. Store least point in the most significant bit.
 const bool useOrbitMasks=getenv("ORBIT_MASKS")!=nullptr;
 const bool validateOrbitMasks=getenv("VALIDATE_ORBIT_MASKS")!=nullptr;
 vector<array<U,128>> gm;
 if(useOrbitMasks){
  gm.resize(G.size());
  for(size_t gi=0;gi<G.size();gi++)
   for(int x=0;x<128;x++)gm[gi][x]=U(1)<<(127-G[gi][x]);
 }
 const bool leftXorGate=getenv("LEFT_XOR_GATE")!=nullptr;
 const bool exactRightQuota=getenv("RIGHT_EXACT_QUOTA")!=nullptr;
 vector<U> leftReach;
 auto lx=[&](int i,int count,int quota){return ((size_t(i)*(l+1)+count)*(qmax+1)+quota);};
 if(leftXorGate){
  leftReach.resize((S.size()+1)*(l+1)*(qmax+1));
  for(int i=int(S.size());i>=0;i--){
   leftReach[lx(i,0,0)]=1;
   if(i==int(S.size())) continue;
   int x=S[i]%mod, off=!F[S[i]];
   for(int c=1;c<=l;c++)for(int q=0;q<=qmax;q++){
    U included=q<off?0:leftReach[lx(i+1,c-1,q-off)];
    U b=leftReach[lx(i+1,c,q)];
    // XOR permutation of a subset of the seven-bit residue universe.
    while(included){
     uint64_t low=uint64_t(included);
     int bit=low?countr_zero(low):64+countr_zero(uint64_t(included>>64));
     included&=included-1;b|=U(1)<<(x^bit);
    }
    leftReach[lx(i,c,q)]=b;
   }
  }
 }
 long long leftXorRejected=0;
 long long maskComparisons=0;
 auto left=[&](auto self,int i,int d,int Xr,int q,int neg,W a)->void{
  if(!peakExtend(popcount(unsigned(neg)),d))return;
  if(leftXorGate && d<l){
   int remainder=(Xr%mod)^sh;
   bool viable=false;
   for(int adding=0;adding<=qmax-q;adding++)if(leftReach[lx(i,l-d,adding)]>>remainder&1){viable=true;break;}
   if(!viable){++leftXorRejected;return;}
  }
  if(d>0&&G.size()>1){
   U p=0;
   if(useOrbitMasks)for(int j=0;j<d;j++)p|=U(1)<<(127-P[j]);
   for(size_t gi=0;gi<G.size();gi++){
    bool smaller=false;
    if(useOrbitMasks){
     const auto &m=gm[gi];U image=0;
     for(int j=0;j<d;j++)image|=m[P[j]];
     smaller=image>p;
     if(validateOrbitMasks)++maskComparisons;
    }
    if(!useOrbitMasks||validateOrbitMasks){
     const auto &g=G[gi];
     X q{};for(int j=0;j<d;j++)q.at(j)=g[P.at(j)];
     for(int j=1;j<d;j++)for(int h=j;h>0&&q[h]<q[h-1];h--)swap(q[h],q[h-1]);
     bool check=lexicographical_compare(q.begin(),q.begin()+d,P.begin(),P.begin()+d);
     if(useOrbitMasks)assert(smaller==check);
     else smaller=check;
    }
    if(smaller)return;
   }
  }
  if(d==l){
   if(Xr%mod!=sh)return;
   Row p{};p.x=P;p.neg=neg;p.q=q;
   uint32_t lo=0;
   for(int j=0;j<l;j++){
    const uint32_t bit=lowCharacters[P[j]]^((neg>>j&1)?fullLow:0);
    p.hi^=lo&bit;lo^=bit;
   }
   assert(lo==(lowCharacters[Xr]^((popcount(unsigned(neg))&1)?fullLow:0)));
   bool viable=false;
   for(int e=0;e<=r;e++)if(sig(A[0]-3*(k-2*(popcount(unsigned(neg))+e)))){viable=true;break;}
   if(viable){B[Xr].push_back(p);++Lcnt;}
   return;
  }
  for(;i<=int(S.size())-(l-d);i++){
   int x=S[i],w=q+!F[x];if(w>qmax)continue;
   P.at(d)=x;
   if(F[x]>=0)self(self,i+1,d+1,Xr^x,w,neg,include(a,C[x],d+1));
   if(F[x]<=0)self(self,i+1,d+1,Xr^x,w,neg|(1<<d),include(a,~C[x],d+1));
  }
 };
 left(left,0,0,0,0,0,init);
 if(validateOrbitMasks)fprintf(stderr,"orbit-mask-exact-comparisons %lld\n",maskComparisons);
 struct Planes{U lo=0,mid=0,hi=0;};
 const bool packedFull=getenv("PACKED_FULL")!=nullptr;
 const bool auditPackedFull=getenv("AUDIT_PACKED_FULL")!=nullptr;
 long long packedComparisons=0;
 auto addPlanes=[](Planes a,U m){
  U carry0=a.lo&m,carry1=a.mid&carry0;
  return Planes{a.lo^m,a.mid^carry0,a.hi^carry1};
 };
 array<vector<Planes>,128> lp;
 const bool canonicalShear=getenv("CANONICAL_SHEAR")!=nullptr;
 array<vector<U>,128> leftSupports;
 long long shearRejected=0;
 array<unsigned,7> fixedShearBasis{};
 for(unsigned x=0;x<64;x++)if(fixed[x]!=fixed[x|64]){
  for(unsigned v=x|64;v;){
   int pivot=countr_zero(v);
   if(fixedShearBasis[pivot])v^=fixedShearBasis[pivot];else{fixedShearBasis[pivot]=v;break;}
  }
 }
 auto shearLeast=[&](U support){
  const uint64_t low=uint64_t(support),high=uint64_t(support>>64);
  auto basis=fixedShearBasis;
  for(uint64_t singles=low^high;singles;singles&=singles-1){
   unsigned x=countr_zero(singles),v=x|64;
   while(v){
    int pivot=countr_zero(v);
    if(basis[pivot])v^=basis[pivot];
    else{
     if(high>>x&1)return false;
     basis[pivot]=v;break;
    }
   }
  }
  return true;
 };
 array<Bucket,128> filter;
 for(int x=0;x<128;x++){
  auto &L=B[x]; if(L.empty())continue;
  if(l)stable_sort(L.begin(),L.end(),[&](const Row& a,const Row& b){return a.x[l-1]<b.x[l-1];});
  auto &T=filter[x];T.words=(L.size()+63)/64;T.okay.resize(Piv*(r+1)*T.words);
  if(qmax)T.counts.resize((L.size()+1)*qmax);
  if(packedFull)lp[x].resize(L.size());
  if(canonicalShear){assert(dim==6);leftSupports[x].resize(L.size());}
  for(size_t i=0;i<L.size();i++){
   const auto &row=L[i];
   for(int q=0;q<qmax;q++)T.counts[(i+1)*qmax+q]=T.counts[i*qmax+q]+(row.q<=q);
   W la=init;
   for(int u=0;u<l;u++){
    U bit=(row.neg>>u&1)?~C[row.x[u]]:C[row.x[u]];
    la=include(la,bit,u+1);
    if(packedFull)lp[x][i]=addPlanes(lp[x][i],bit);
    if(canonicalShear)leftSupports[x][i]|=U(1)<<row.x[u];
   }
   for(int b=0;b<=r;b++){
    U badfreq=0;
    for(int j=0;j<=l;j++)badfreq|=la[j]&bad[b+j];
    for(int j=0;j<Piv;j++)if(!(badfreq>>ord[j+1]&1))
     T.okay[(j*(r+1)+b)*T.words+i/64]|=uint64_t(1)<<(i%64);
   }
  }
 }
 array<array<int,2>,128> halfZeros{};
 for(int z=1;z<128;z++)for(int x=0;x<128;x++)if(!F[x])++halfZeros[z][chi(x,z)<0];
 const bool auditCache=getenv("VALIDATE_CACHE")!=nullptr;
 const bool phaseTable=getenv("PHASE_TABLE")!=nullptr;
 const bool validatePhaseTable=getenv("VALIDATE_PHASE_TABLE")!=nullptr;
 static vector<uint8_t> rank6Table;
 const bool tableWarm=!rank6Table.empty();
 array<uint32_t,256> quadOffset{};
 long long checkedPhaseTable=0;
 if(phaseTable){
  for(unsigned x=0;x<256;x++){
   for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)
    quadOffset[x]|=uint32_t(((x^(x>>(i+1))^(x>>(j+1)))&1))<<(pos[i][j]-8);
  }
  rank6Table.resize(1u<<21);
  if(tableWarm){}
  else if(const char* cache=getenv("AUDITED_PHASE_TABLE")){
   FILE* f=fopen(cache,"rb");
   assert(f&&fread(rank6Table.data(),1,rank6Table.size(),f)==rank6Table.size());
   assert(fgetc(f)==EOF&&fclose(f)==0);
  }else for(uint32_t a=0;a<rank6Table.size();a++){
   array<unsigned,7>M{},basis{};
   for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if(a>>(pos[i][j]-8)&1){
    M[i]|=1u<<j;M[j]|=1u<<i;
   }
   int width=0;
   for(auto row:M)while(row){
    int i=countr_zero(row);
    if(basis[i])row^=basis[i];else{basis[i]=row;++width;break;}
   }
   if(width!=6)continue;
   unsigned z=0;
   for(int i=6;i>=0;i--)if(!basis[i]||(popcount(basis[i]&z)&1))z|=1u<<i;
   assert(z);
   bool h=false;
   for(int i=0;i<7;i++)if(z>>i&1)h^=popcount(M[i]&z&((1u<<i)-1))&1;
   rank6Table[a]=uint8_t(2*z+h);
  }
 }
 auto necessaryPhase=[&](const Row& t,const X& right,int rightNeg,int leftX,uint32_t rlo,uint32_t rhi){
  const uint32_t llo=lowCharacters[leftX]^((popcount(unsigned(t.neg))&1)?fullLow:0);
  const uint32_t lo=llo^rlo,hi=t.hi^rhi^(llo&rlo);
  if(auditCache){
   uint32_t beforeLo=0,beforeHi=0;
   for(int i=0;i<k;i++){
    const int x=i<l?t.x[i]:right[i-l];
    const bool neg=i<l?(t.neg>>i&1):(rightNeg>>(i-l)&1);
    const uint32_t bit=lowCharacters[x]^(neg?fullLow:0);
    beforeHi^=beforeLo&bit;beforeLo^=bit;
   }
   assert(beforeLo==lo&&beforeHi==hi);
  }
  const uint32_t q=((q0bits&~lo)|(q1bits&lo))^hi;
  const int q0=q&1;
  const int packed=phaseTable?rank6Table[(q>>8)^quadOffset[q&255]]:0;
  const int zFast=packed>>1;
  const unsigned axes=(q>>1)&127;
  const unsigned lFast=axes^(q0?127u:0u);
  const int hFast=(packed&1)^(popcount(lFast&unsigned(zFast))&1);
  auto capOK=[&](int z,int h){
   int up=halfZeros[z][h^1],np=fixedQuota;
   for(int i=0;i<k;i++){
    const int x=i<l?t.x[i]:right[i-l];
    const bool off=(chi(x,z)<0)!=h;
    if(!F[x])++np;
    else if(off)--up;
   }
   return up>=threshold+4*np;
  };
  if(phaseTable&&!validatePhaseTable)return zFast&&capOK(zFast,hFast);
  if(phaseTable)++checkedPhaseTable;
  int linear=0;
  array<int,7> M{},reduced{};
  for(int i=0;i<7;i++)linear|=(q0^int(q>>(i+1)&1))<<i;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)
   if((q>>pos[i][j]&1)^q0^(linear>>i&1)^(linear>>j&1)){
    M[i]|=1<<j;M[j]|=1<<i;
   }
  int width=0;
  for(int row:M){
   while(row){
    const int i=countr_zero(unsigned(row));
    if(reduced[i])row^=reduced[i];
    else{reduced[i]=row;width++;break;}
   }
  }
  if(phaseTable)assert((width==6)==bool(zFast));
  if(width!=6)return false;
  int z=0;
  for(int i=6;i>=0;i--){
   if(!reduced[i])z|=1<<i;
   else if(popcount(unsigned(reduced[i]&z))&1)z|=1<<i;
  }
  assert(z);
  int h=popcount(unsigned(z&linear))&1;
  for(int i=0;i<7;i++)if(z>>i&1)h^=popcount(unsigned(M[i]&z&((1<<i)-1)))&1;
  if(phaseTable)assert(z==zFast&&h==hFast);
  return capOK(z,h);
 };
 // For a given first right point and residual outside budget, mark
 // XOR buckets with at least one feasible earlier left row.
 const bool xorGate=getenv("RIGHT_XOR_GATE")!=nullptr;
 array<array<U,7>,128> avail{},availExact{};
 using Reach=array<U,128>;
 vector<Reach> reach;
 auto ix=[&](int i,int n,int q){return ((size_t(i)*(r+1)+n)*(qmax+1)+q);};
 if(xorGate){
  for(int x=0;x<128;x++){
   array<int,7> first{};first.fill(128);
   for(const auto& p:B[x])first[p.q]=min(first[p.q],int(p.x[l-1]));
   for(int q=0;q<=qmax;q++)
    for(int pos=first[q]+1;pos<128;pos++)availExact[pos][q]|=U(1)<<x;
   for(int q=1;q<=qmax;q++)first[q]=min(first[q],first[q-1]);
   for(int q=0;q<=qmax;q++)
    for(int pos=first[q]+1;pos<128;pos++)avail[pos][q]|=U(1)<<x;
  }
  reach.resize((S.size()+1)*(r+1)*(qmax+1));
  for(int i=int(S.size());i>=0;i--){
   for(int x=0;x<128;x++)reach[ix(i,0,0)][x]=U(1)<<x;
   if(i==int(S.size()))continue;
   const int pos=S[i],q=!F[pos];
   for(int n=1;n<=r;n++)for(int s=0;s<=qmax;s++)
    for(int x=0;x<128;x++)
     reach[ix(i,n,s)][x]=reach[ix(i+1,n,s)][x]|
       (s<q?U(0):reach[ix(i+1,n-1,s-q)][x^pos]);
  }
 }
 long long xorRejected=0;
 long long earlyPhaseRejected=0;
 const bool usePhasePrefix=getenv("PHASE_PREFIX")!=nullptr;
 // A right prefix has at most six selected rows. Three planes
 // suffice to hold all 128 disagreement counts exactly.
 using RCounts=Planes;
 const auto& addRight=addPlanes;
 auto right=[&](auto self,int i,int d,int Xr,int q,int neg,RCounts a)->void{
  if(!peakExtend(popcount(unsigned(neg)),d))return;
  if(xorGate&&d>0&&d<r){
   bool viable=false;
   for(int s=0;s<=qmax-q;s++){
    U candidates=reach[ix(i,r-d,s)][Xr^target];
    if(!candidates)continue;
    U allowed=0;
    if(exactRightQuota){
     unsigned valid=unsigned(qmask)>>(q+s);
     for(;valid;valid&=valid-1)allowed|=availExact[P[0]][countr_zero(valid)];
    }else allowed=avail[P[0]][qmax-q-s];
    if(candidates&allowed){viable=true;break;}
   }
   if(!viable){++xorRejected;return;}
  }
  if(d==r){
   if((Xr^target)%mod!=sh)return;
   ++Rcnt;
   const auto &L=B[Xr^target];
   const auto &I=filter[Xr^target];
   if(L.empty())return;
   const size_t lim=(l&&r)?(lower_bound(L.begin(),L.end(),P[0],
      [&](const Row& a,unsigned char x){return a.x[l-1]<x;})-L.begin()):L.size();
   if(!lim)return;
   paired+=q?I.counts[lim*qmax+qmax-q]:lim;
   uint32_t rlo=0,rhi=0;
   if(usePhasePrefix)for(int j=0;j<r;j++){
    const uint32_t bit=lowCharacters[P[j]]^((neg>>j&1)?fullLow:0);
    rhi^=rlo&bit;rlo^=bit;
   }
   array<const uint64_t*,Piv> masks{};
   for(int j=0;j<Piv;j++){
    const int y=ord[j+1];
    const int b=int(a.lo>>y&1)+2*int(a.mid>>y&1)+4*int(a.hi>>y&1);
    assert(b<=r);masks[j]=I.okay.data()+(j*(r+1)+b)*I.words;
   }
   U rightSupport=0;
   if(canonicalShear)for(int j=0;j<r;j++)rightSupport|=U(1)<<P[j];
   W rightClasses{};
   bool ready=false;
   for(size_t w=0;w<(lim+63)/64;w++){
    uint64_t bits=(w+1==(lim+63)/64&&lim%64)?((uint64_t(1)<<(lim%64))-1):~uint64_t(0);
    for(auto p:masks){bits&=p[w];if(!bits)break;}
    for(;bits;bits&=bits-1){
    const size_t rowID=w*64+countr_zero(bits);
    const auto &p=L[rowID];
    if(p.q+q>qmax||!(qmask>>(p.q+q)&1))continue;
    if(canonicalShear&&!shearLeast(rightSupport|leftSupports[Xr^target][rowID])){++shearRejected;continue;}
    if(usePhasePrefix&&!necessaryPhase(p,P,neg,Xr^target,rlo,rhi)){++earlyPhaseRejected;continue;}
    if((!packedFull||auditPackedFull)&&!ready){
     for(int b=0;b<=r;b++)
      rightClasses[b]=(b&1?a.lo:~a.lo)&(b&2?a.mid:~a.mid)&(b&4?a.hi:~a.hi);
     ready=true;
    }
    bool exact=true;
    if(packedFull){
     const auto p=lp[Xr^target][rowID];
     U c1=a.lo&p.lo, c2=(a.mid&p.mid)|((a.mid^p.mid)&c1);
     U d0=a.lo^p.lo, d1=a.mid^p.mid^c1, d2=a.hi^p.hi^c2;
     U d3=(a.hi&p.hi)|((a.hi^p.hi)&c2);
     U A01[4]={~d0&~d1,d0&~d1,~d0&d1,d0&d1};
     U A23[4]={~d2&~d3,d2&~d3,~d2&d3,d2&d3};
     for(int j=0;j<=k;j++)if(A01[j&3]&A23[j>>2]&bad[j]){exact=false;break;}
    }
    bool ok=true;
    if(!packedFull||auditPackedFull){
     W la=init;
     for(int u=0;u<l;u++)la=include(la,(p.neg>>u&1)?~C[p.x[u]]:C[p.x[u]],u+1);
     for(int b=0;b<=r&&ok;b++)for(int j=0;j<=l;j++)if(rightClasses[b]&la[j]&bad[b+j]){
      ok=false;break;
     }
     if(packedFull){++packedComparisons;assert(ok==exact);}
    }else ok=exact;
    if(!ok)continue;++scalar;
    V f{},T{},W{},Q{};
    for(int i=0;i<l;i++)f[p.x[i]]=1-2*(p.neg>>i&1);
    for(int i=0;i<r;i++)f[P[i]]=1-2*(neg>>i&1);
    T=f;H(T);
    for(int y=0;y<128;y++){int s=sig(A[y]-3*T[y]);assert(s);W[y]=s;Q[y]=s<0;}
    if(polar_rank(Q)!=6)continue;++phase;H(W);
    for(int x=0;x<128;x++)if(fixed[x]){assert(!f[x]);f[x]=fixed[x];}
    for(int y=0;y<128;y++)if(f[y]&&W[y]&&W[y]!=16*f[y]){ok=false;break;}
    if(!ok)continue;
    int z=0,h=!W[0];
    for(int v=1;v<128;v++){
     bool good=true;for(int y=0;y<128;y++)if(bool(W[y])!=(chi(y,v)==(h?-1:1))){good=false;break;}
     if(good){z=v;break;}
    }
    assert(z);++pins;
    int up=0;for(int y=0;y<128;y++)if(!W[y]){if(!F[y])++up;else if(f[y])--up;}
    if(up<threshold+4*(p.q+q+fixedQuota))continue;
    ++cap;
    printf("pin %d %d %d",K,z,h);for(int y=0;y<128;y++)if(f[y])printf(" %d:%d",y,f[y]);puts("");
    }
   }
   return;
  }
  for(;i<=int(S.size())-(r-d);i++){
   int x=S[i],w=q+!F[x];if(w>qmax)continue;
   P.at(d)=x;
   if(F[x]>=0)self(self,i+1,d+1,Xr^x,w,neg,addRight(a,C[x]));
   if(F[x]<=0)self(self,i+1,d+1,Xr^x,w,neg|(1<<d),addRight(a,~C[x]));
  }
 };
 // A complete right half needs a disjoint, strictly earlier left half.
 // Each bucket is sorted by its last position before the right traversal.
 int cut=0;
 if(l&&r&&getenv("RIGHT_START_GATE")){
  int firstPossible=128;
  for(const auto &v:B)if(!v.empty())firstPossible=min(firstPossible,int(v.front().x[l-1]));
  cut=upper_bound(S.begin(),S.end(),firstPossible)-S.begin();
 }
 right(right,cut,0,0,0,0,RCounts{});
 if(phaseTable&&validatePhaseTable)fprintf(stderr,"phase-table-exact-comparisons %lld\n",checkedPhaseTable);
 if(canonicalShear)fprintf(stderr,"affine-shear-prefix-rejections %lld\n",shearRejected);
 if(leftXorGate)fprintf(stderr,"left-xor-prefix-rejections %lld\n",leftXorRejected);
 if(xorGate)fprintf(stderr,"xor-prefix-rejections %lld\n",xorRejected);
 if(usePhasePrefix)fprintf(stderr,"phase-prefix-rejections %lld\n",earlyPhaseRejected);
 if(auditPackedFull)fprintf(stderr,"packed-full-exact-comparisons %lld\n",packedComparisons);
 printf("terminal %lld %lld %lld %lld %lld %lld %lld\n",Lcnt,Rcnt,paired,scalar,phase,pins,cap);
 return 0;
}

#undef main
int main(int argc,char** argv){
 assert(argc==5);
 int q=std::stoi(argv[1]);assert(2<=q&&q<=6);
 std::ifstream base(argv[2]),atlas(argv[3]),job(argv[4]);assert(base&&atlas&&job);
 std::string baseText((std::istreambuf_iterator<char>(base)),{});
 assert(!baseText.empty());
 int need=-1,id=-1,done=0;
 FILE* orig=stdin;
 while(job>>need){
  assert(need>id);
  std::vector<int>pair(2*q);int n;
  while(id<need){
   int next;
   assert(bool(atlas>>next)&&next==id+1);id=next;
   for(int& v:pair)assert(bool(atlas>>v));
   assert(bool(atlas>>n));
  }
  std::string in=baseText+"\n";
  for(int v:pair)in+=std::to_string(v)+" ";
  in+="\n";
  FILE* f=fmemopen(in.data(),in.size(),"r");assert(f);stdin=f;
  char p0[]="fixed",p1[]="6",p2[]="12",p3[]="18",p4[]="0",p5[]="1",p6[]="1";
  char p7[2]={char('0'+q),0};
  char* a[]={p0,p1,p2,p3,p4,p5,p6,p7,nullptr};
  printf("case %d\n",id);
  assert(FixedZerosOneCase(8,a)==0);
  assert(!fclose(f));stdin=orig;
  ++done;
 }
 assert(job.eof());printf("batch-terminal %d\n",done);
}
