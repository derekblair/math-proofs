// Generate the L=6 paw normalized real two-bucket join. C++20.
// Usage: l6paw-generate PROFILES.bin L6PAW-PAIRS.bin [expected_profile_count]
// Input: exact 10 bytes per atlas record, type 0..26, orders B,C,D little-endian.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using H=array<int,3>;
using Key=array<H,3>;
using Full=array<array<uint8_t,3>,10>;
using Vec=array<uint8_t,10>;
constexpr H L{9,10,10}, Z{11,9,9}, P{10,11,8}, Nneg{10,8,11};
constexpr array<H,4> M{Z,P,Nneg,L};
constexpr array<const char*,25> S{"0000","0001","0010","0011","0012","0110","0111","0120","0121","0122","1000","1001","1010","1011","1012","1020","1021","1022","1110","1111","1120","1121","1122","1220","1221"}; // AB,BC,BD,CD
constexpr H KZ{1,-1,0}, KP{1,0,-1}; // second lookup histogram minus first
int mod(int x){return (x+30)%3;}
array<int,3> digits(int z){return {z%3,z/3%3,z/9%3};}
struct Row {
 Key lookup{};
 Full partial{};
};
Row make(const Vec& v,int shift,int t,bool second){
 Row out;auto z=digits(shift);
 for(int x:v){
  auto d=digits(x);
  array<int,5> a{0,t,0,0,0};
  for(int j=0;j<3;j++){
   int f=mod(d[j]+z[j]);out.lookup[j][f]++;
   a[j+2]=mod(f-(second?1:0));
  }
  int e=0;
  for(int i=0;i<4;i++)for(int j=i+1;j<5;j++)
   out.partial[e++][mod(a[j]-a[i])]++;
 }
 return out;
}
uint64_t key(const Key& K){
 uint64_t z=0;for(int i=0;i<3;i++)for(int d=0;d<3;d++){
  if(K[i][d]<0||K[i][d]>10)throw runtime_error("lookup digit");
  z=z*11+K[i][d];
 }
 return z;
}
using Both=array<H,10>;
bool fit(const H& a,const H& h,int s){
 for(int v=0;v<3;v++)if(a[v]>h[mod(v-s)])return false;
 return true;
}
bool direct(const Both& h,const char* S0,int b,int c,int d){
 const array<int,10> shifts{0,b,c,d,b,c,d,c-b,d-b,d-c};
 for(int e=0;e<10;e++)if(!fit(h[e],e==4?M[S0[0]-'0']:e==7?M[S0[1]-'0']:e==8?M[S0[2]-'0']:e==9?M[S0[3]-'0']:L,shifts[e]))return false;
 return true;
}
struct Count {
 uint64_t anchor=0, nonnegative=0, lookup=0, joined=0, passB=0, pairs=0, shifts=0;
};
int main(int argc,char**argv){
 if(argc<3||argc>4)throw runtime_error("usage: generator PROFILES.bin OUTPUT.bin [expected_profile_count]");
 size_t want=argc==4?stoul(argv[3]):42382;
 ifstream in(argv[1],ios::binary);
 if(!in)throw runtime_error("cannot open atlas");
 vector<uint8_t> bytes((istreambuf_iterator<char>(in)),{});
 if(bytes.size()!=10*want||want==0||want>1000000)throw runtime_error("atlas byte count");
 if(any_of(bytes.begin(),bytes.end(),[](int x){return x>26;}))throw runtime_error("atlas digit out of range");
 vector<Vec> A(want);
 for(size_t i=0;i<want;i++)copy_n(bytes.begin()+10*i,10,A[i].begin());
 vector<Full> second(27*want);
 unordered_map<uint64_t,vector<uint32_t>> index;
 for(uint32_t i=0;i<want;i++)for(int z=0;z<27;z++){
  uint32_t j=27*i+z;
  Row v=make(A[i],z,2,true);second[j]=v.partial;index[key(v.lookup)].push_back(j);
 }
 struct AnchorCount { uint64_t nonnegative=0,lookup=0,joins=0; };
 array<AnchorCount,2> anchors{};
 array<Count,25> N{};
 struct Packed { uint32_t j; uint8_t b; array<uint16_t,25> mask{}; };
 vector<Packed> pending;
 ofstream out(argv[2],ios::binary);
 if(!out)throw runtime_error("cannot open output");
 uint64_t hashv=1469598103934665603ULL, distinct=0, shared=0;
 auto put=[&](uint8_t a){out.put(char(a));hashv=(hashv^a)*1099511628211ULL;};
 auto put32=[&](uint32_t a){for(int i=0;i<4;i++)put(uint8_t(a>>(8*i)));};
 for(uint32_t i=0;i<want;i++){
  Row first=make(A[i],0,1,false);
  for(int ab=0;ab<2;ab++){
   const H& K=ab?KP:KZ; auto& n=anchors[ab];
   for(int b=0;b<3;b++){
    Key lookup=first.lookup; bool good=true;
    for(int v=0;v<3;v++){
     lookup[0][v]+=K[mod(v-b)];
     if(lookup[0][v]<0||lookup[0][v]>10)good=false;
    }
    if(!good)continue; n.nonnegative++;
    auto it=index.find(key(lookup)); if(it==index.end())continue; n.lookup++;
    for(uint32_t j:it->second){
     n.joins++;
     Both h{};
     for(int e=0;e<10;e++)for(int v=0;v<3;v++)h[e][v]=first.partial[e][v]+second[j][e][v];
     if(!fit(h[0],L,0)||!fit(h[1],L,b)||!fit(h[4],M[ab],b))continue;
     bool anchorC[3]{},anchorD[3]{};
     for(int t=0;t<3;t++){
      anchorC[t]=fit(h[2],L,t)&&fit(h[5],L,t);
      anchorD[t]=fit(h[3],L,t)&&fit(h[6],L,t);
     }
     array<array<array<bool,3>,3>,3> tri{};
     for(int t=0;t<3;t++)for(int sign=0;sign<3;sign++){
      tri[0][sign][t]=anchorC[t]&&fit(h[7],M[sign],t-b);
      tri[1][sign][t]=anchorD[t]&&fit(h[8],M[sign],t-b);
      tri[2][sign][t]=fit(h[9],M[sign],t);
     }
     Packed pack{j,uint8_t(b)};
     for(int phase=0;phase<25;phase++){
      const char* q=S[phase];if(q[0]-'0'!=ab)continue;
      const auto& mc=tri[0][q[1]-'0'];const auto& md=tri[1][q[2]-'0']; const auto& mcd=tri[2][q[3]-'0'];
      uint16_t mask=0;
      for(int c=0;c<3;c++)if(mc[c])for(int d=0;d<3;d++)if(md[d]&&mcd[mod(d-c)])mask|=1U<<(c+3*d);
      if(!mask)continue;
      uint16_t independentMask=0;
      for(int c=0;c<3;c++)for(int d=0;d<3;d++)if(direct(h,q,b,c,d))independentMask|=1U<<(c+3*d);
      if(mask!=independentMask)throw runtime_error("factored/direct shift mask");
      pack.mask[phase]=mask; N[phase].pairs++; N[phase].shifts+=popcount(mask);
     }
     if(any_of(pack.mask.begin(),pack.mask.end(),[](auto v){return v!=0;}))pending.push_back(pack);
    }
   }
  }
  sort(pending.begin(),pending.end(),[](const auto& a,const auto& b){return a.j<b.j;});
  uint32_t prev=UINT32_MAX;
  for(const auto& p:pending){
   if(p.j==prev)throw runtime_error("duplicate pair ID / overlapping anchor defects");
   prev=p.j;
   put32(27*i);put32(p.j);put(p.b);distinct++;
   shared+=count_if(p.mask.begin(),p.mask.end(),[](auto x){return x!=0;})>1;
   uint32_t bits=0;int len=0,nbytes=0;
   for(uint16_t m:p.mask){
    bits|=uint32_t(m)<<len;len+=9;
    while(len>=8){put(uint8_t(bits));bits>>=8;len-=8;nbytes++;}
   }
   if(len){put(uint8_t(bits));nbytes++;}
   if(nbytes!=29)throw runtime_error("packed phase byte count");
  }
  pending.clear();
 }
 out.flush();if(!out)throw runtime_error("write error");
 cout<<"atlas "<<want<<" translated "<<second.size()<<" keys "<<index.size()<<"\n";
 for(int a=0;a<2;a++) {
  auto x=anchors[a];
  cout<<"anchor "<<a<<" nonnegative "<<x.nonnegative<<" hit-keys "<<x.lookup<<" join "<<x.joins<<"\n";
 }
 for(int s=0;s<25;s++) {
  auto n=N[s];
  cout<<"phase "<<S[s]<<" pairs "<<n.pairs<<" shifts "<<n.shifts<<"\n";
 }
 cout<<"record-bytes 38 distinct "<<distinct<<" shared "<<shared<<" fnv64 "<<hashv<<"\n";
}
