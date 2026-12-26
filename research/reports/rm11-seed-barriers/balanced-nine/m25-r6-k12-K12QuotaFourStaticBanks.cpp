#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=__uint128_t;
using V=std::array<int,128>;
int C(int x,int y){return std::popcount(unsigned(x&y))&1?-1:1;}
int S(int v){for(int t:{6,-2,-10,-18}){if(v==t)return 1;if(v==-t)return -1;}return 0;}
void H(V& a){for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(!(y&b)){int x=a[y],z=a[y|b];a[y]=x+z;a[y|b]=x-z;}}
struct Row{std::array<unsigned char,4>x{};U lo=0,hi=0,top=0;uint32_t ll=0,hh=0;unsigned xr=0;};
constexpr int slots=11;
std::array<int,32> slot{};
struct Bank{
 std::vector<Row> rows;std::vector<uint64_t> bits;size_t words=0;
 const uint64_t* at(int y,int a)const{return bits.data()+(slots*y+slot[a])*words;}
};
int main(int ac,char**av){
 assert(ac==7);int q=std::stoi(av[6]);assert(q==4);
 { int n=0;for(unsigned a=0;a<32;a++)if(!(a&21)||!(a&10))slot[a]=n++;else slot[a]=-1;assert(n==slots); }
 const int m=8,rc=4,lc=4,threshold=22;
 std::ifstream base(av[1]),table(av[2],std::ios::binary),atlas(av[3]),ids(av[4]);assert(base&&table&&atlas&&ids);
 int pool=std::stoi(av[5]);assert(pool>=0&&pool<=128);
 std::string rep;assert(bool(base>>rep)&&rep=="rep");
 V F{},A{};for(int x=0;x<64;x++)assert(bool(base>>F[x]));
 for(int x=64;x<128;x++)F[x]=F[x&63];
 for(int y=0;y<64;y++)assert(bool(base>>A[y]));
 V verify=F;H(verify);assert(A==verify);
 std::vector<uint8_t>rank(1u<<21);
 assert(bool(table.read(reinterpret_cast<char*>(rank.data()),rank.size()))&&table.peek()==EOF);
 std::array<int,29> chart{};int j=1;
 for(int i=0;i<7;i++)chart[j++]=1<<i;
 for(int i=0;i<7;i++)for(int k=i+1;k<7;k++)chart[j++]=(1<<i)|(1<<k);
 std::array<uint32_t,256> qa{};
 for(unsigned x=0;x<256;x++)for(int i=0,p=0;i<7;i++)for(int k=i+1;k<7;k++)
  qa[x]|=uint32_t((x^(x>>(i+1))^(x>>(k+1)))&1)<<p++;
 std::vector<unsigned> sites;std::array<U,128> cm{};
 for(unsigned x=0;x<128;x++)if(F[x]){
  sites.push_back(x);for(int y=0;y<128;y++)if(F[x]*C(x,y)<0)cm[x]|=U(1)<<y;
 }
 if(pool)sites.resize(std::min<size_t>(pool,sites.size()));
 std::vector<Row> right;std::array<Bank,128>B;
 auto add=[&](std::array<unsigned char,4> t,int n,bool left){
  Row r{};r.x=t;
  for(int i=0;i<n;i++){
   unsigned x=t[i];U bit=cm[x],carry=r.lo&bit,carry2=r.hi&carry;
   r.lo^=bit;r.hi^=carry;r.top^=carry2;r.xr^=x;
  }
  for(unsigned h=0;h<29;h++){
   r.ll|=uint32_t(r.lo>>chart[h]&1)<<h;r.hh|=uint32_t(r.hi>>chart[h]&1)<<h;
  }
  if(left)B[r.xr].rows.push_back(r);else right.push_back(r);
 };
 for(unsigned i=0;i<sites.size();i++)for(unsigned k=i+1;k<sites.size();k++)for(unsigned l=k+1;l<sites.size();l++){
  std::array<unsigned char,4> x{uint8_t(sites[i]),uint8_t(sites[k]),uint8_t(sites[l]),0};
  for(size_t u=l+1;u<sites.size();u++){x[3]=sites[u];add(x,4,true);add(x,4,false);}
 }
 const bool rightPosting=getenv("RIGHT_PREPOST")!=nullptr;
 const size_t words=(right.size()+63)/64;
 std::vector<uint64_t> rightBits;
 std::array<std::array<size_t,5>,128> rightCounts{};
 auto rm=[&](int y,int c){return rightBits.data()+(5*y+c)*words;};
 if(rightPosting){
  rightBits.resize(128*5*words);
  for(int y=0;y<128;y++)for(size_t i=0;i<right.size();i++){
   const auto& r=right[i];int cnt=int(r.lo>>y&1)+2*int(r.hi>>y&1)+4*int(r.top>>y&1);
   rm(y,cnt)[i/64]|=uint64_t(1)<<(i%64);rightCounts[y][cnt]++;
  }
 }
 for(auto& b:B){
  auto& rows=b.rows;if(rows.empty())continue;
  std::sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.x[3]<b.x[3];});
  b.words=(rows.size()+63)/64;b.bits.resize(128*slots*b.words);
  for(int y=0;y<128;y++){
   for(size_t i=0;i<rows.size();i++){
    const auto& r=rows[i];
    int k=int(r.lo>>y&1)+2*int(r.hi>>y&1)+4*int(r.top>>y&1);
    b.bits[(slots*y+slot[1<<k])*b.words+i/64]|=uint64_t(1)<<(i%64);
   }
   for(unsigned m=1;m<32;m++)if(slot[m]>=0&&(m&(m-1))){
    unsigned k=m&-m;
    for(size_t w=0;w<b.words;w++)
     b.bits[(slots*y+slot[m])*b.words+w]=b.at(y,k)[w]|b.at(y,m^k)[w];
   }
  }
 }
 std::array<std::array<size_t,128>,128> cutoff{};
 for(unsigned x=0;x<128;x++){
  const auto& rows=B[x].rows;size_t i=0;
  for(unsigned y=0;y<128;y++){
   while(i<rows.size()&&rows[i].x[3]<y)i++;
   cutoff[x][y]=i;
  }
 }
 std::array<std::array<int,2>,128> half{};
 for(int z=1;z<128;z++)for(int x=0;x<128;x++)if(!F[x])++half[z][C(x,z)<0];
 int pos=-1,id,count=0; unsigned long long global=0;
 while(ids>>id){
  assert(id>pos);std::vector<std::pair<int,int>> X(q);
  while(pos<id){
   int no,weight;assert(bool(atlas>>no)&&no==pos+1);pos=no;
   for(auto& [x,s]:X)assert(bool(atlas>>x>>s)&&0<=x&&x<128&&!F[x]&&abs(s)==1);
   assert(bool(atlas>>weight));
  }
  auto A1=A;for(auto [x,s]:X)for(int y=0;y<128;y++)A1[y]-=3*s*C(x,y);
  int target=0;for(int i=0;i<7;i++)if((A1[1<<i]-A1[0])&2)target|=1<<i;
  for(int y=0;y<128;y++)assert(((A1[y]-A1[0])&3)==2*(C(target,y)<0));
  uint32_t q0=0,q1=0;
  for(int p=0;p<29;p++){unsigned v=A1[chart[p]]-3*m;q0|=uint32_t((v&7)==2)<<p;q1|=uint32_t(((v+6)&7)==2)<<p;}
  std::array<std::array<unsigned,5>,128> good{};
  std::array<U,9> bad{};
  std::array<int,128> ord{},score{};
  constexpr int choose[]={1,3,3,1},choose4[]={1,4,6,4,1};
  for(int y=0;y<128;y++){
   ord[y]=y;
   for(int b=0;b<=m;b++)if(!S(A1[y]-3*(m-2*b)))bad[b]|=U(1)<<y;
   for(int i=0;i<=rc;i++)for(int k=0;k<=lc;k++)if(!(bad[i+k]>>y&1)){
    good[y][i]|=1u<<k;score[y]+=choose4[i]*choose4[k];
   }
  }
  std::stable_sort(ord.begin(),ord.end(),[&](int a,int b){return score[a]<score[b];});
  unsigned long long visits=0,phase=0,pass=0,pins=0;
  std::cout<<"case "<<id<<'\n';
  auto visitRight=[&](const Row& r)->void{
   const auto& b=B[r.xr^target];const auto& L=b.rows;
   if(L.empty())return;
   const size_t lim=cutoff[r.xr^target][r.x[0]];
   if(!lim)return;
   std::array<const uint64_t*,24> filters{};
   bool nonempty=true;
   for(int k=0;k<24;k++){
    int y=ord[k],g=good[y][int(r.lo>>y&1)+2*int(r.hi>>y&1)+4*int(r.top>>y&1)];
    assert(slot[g]>=0);
    if(!g){nonempty=false;break;}
    filters[k]=b.at(y,g);
   }
   if(!nonempty)return;
   for(size_t w=0;w<(lim+63)/64;w++){
    uint64_t bits=(w+1==(lim+63)/64&&lim%64)?((1ULL<<(lim%64))-1):~0ULL;
    for(auto f:filters){bits&=f[w];if(!bits)break;}
    for(;bits;bits&=bits-1){
     const auto& l=L[w*64+std::countr_zero(bits)];++visits;
     uint32_t ll=l.ll^r.ll,hh=l.hh^r.hh^(l.ll&r.ll);
     uint32_t Q=((q0&~ll)|(q1&ll))^hh;
     int p=rank[(Q>>8)^qa[Q&255]],z=p>>1;
     if(!z)continue;
     unsigned lin=(Q>>1)&127;if(Q&1)lin^=127;
     int h=(p&1)^(std::popcount(lin&unsigned(z))&1);
     int up=half[z][h^1];
     if(up<threshold)continue;
     for(int t=0;t<lc;t++)if((C(l.x[t],z)<0)!=h)--up;
     for(int t=0;t<rc;t++)if((C(r.x[t],z)<0)!=h)--up;
     if(up<threshold)continue;
     ++phase;
     U c=l.lo&r.lo,c2=(l.hi&r.hi)|((l.hi^r.hi)&c);
     U high=l.top^r.top^c2,top=(l.top&r.top)|((l.top^r.top)&c2);
     U a=l.lo^r.lo,d=l.hi^r.hi^c;
     std::array<U,4>M{~a&~d,a&~d,~a&d,a&d};
     bool ok=true;for(int k=0;k<=m;k++)if((M[k&3]&(k&4?high:~high)&(k&8?top:~top))&bad[k]){ok=false;break;}
     if(!ok)continue;
     ++pass;
     V correction{},T{},W{},P{};for(int j=0;j<lc;j++)correction[l.x[j]]=F[l.x[j]];for(int j=0;j<rc;j++)correction[r.x[j]]=F[r.x[j]];
     T=correction;H(T);for(int y=0;y<128;y++){W[y]=S(A1[y]-3*T[y]);assert(W[y]);P[y]=W[y]<0;}
     for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(y&b)P[y]^=P[y^b];
     for(unsigned y=0;y<128;y++)if(std::popcount(y)>2&&P[y])ok=false;
     if(!ok)continue;H(W);
     for(int x=0;x<128;x++)assert(std::abs(W[x])==((C(x,z)<0)==h?16:0));
     for(auto [x,s]:X)correction[x]=s;
     for(int x=0;x<128;x++)if(correction[x]&&W[x]&&W[x]!=16*correction[x])ok=false;
     if(!ok)continue;
     ++pins;
     std::cout<<"pin 12 "<<z<<' '<<h;
     for(int x=0;x<128;x++)if(correction[x])std::cout<<' '<<x<<':'<<correction[x];
     std::cout<<'\n';
    }
   }
  };
  if(score[ord[0]]>0){
   if(!rightPosting){for(const auto& r:right)visitRight(r);}
   else{
    std::array<int,128> yorder{};std::array<size_t,128> avail{};
    std::array<unsigned,128> masks{};
    for(int y=0;y<128;y++){
     yorder[y]=y;
     for(int c=0;c<=rc;c++)if(good[y][c]){masks[y]|=1u<<c;avail[y]+=rightCounts[y][c];}
    }
    std::stable_sort(yorder.begin(),yorder.end(),[&](int a,int b){return avail[a]<avail[b];});
    std::array<std::array<const uint64_t*,5>,8> f{};
    std::array<int,8> sizes{};int nfilters=0;
    for(int y:yorder){
     if(nfilters==8||avail[y]==right.size())break;
     for(unsigned a=masks[y];a;a&=a-1)f[nfilters][sizes[nfilters]++]=rm(y,std::countr_zero(a));
     nfilters++;
    }
    for(size_t w=0;w<words;w++){
     uint64_t bits=(w+1==words&&right.size()%64)?((1ULL<<(right.size()%64))-1):~0ULL;
     for(int j=0;j<nfilters&&bits;j++){
      uint64_t u=0;for(int l=0;l<sizes[j];l++)u|=f[j][l][w];bits&=u;
     }
     for(;bits;bits&=bits-1)visitRight(right[w*64+std::countr_zero(bits)]);
    }
   }
  }
  ++count;global+=pins;
  std::cout<<"static-terminal "<<id<<' '<<visits<<' '<<phase<<' '<<pass<<' '<<pins<<'\n';
 }
 assert(ids.eof());
 std::cout<<"static-batch-terminal "<<count<<' '<<global<<'\n';
}
