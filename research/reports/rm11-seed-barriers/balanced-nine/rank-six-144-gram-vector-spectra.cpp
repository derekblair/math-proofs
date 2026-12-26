#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#if defined(__AVX512BW__) || defined(__BMI2__)
#include <immintrin.h>
#endif
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using Y=array<int,64>;
using Vec=array<int,3>;
using Hist=vector<pair<int,int>>;
constexpr int JN=33,NN=2*16*JN;
array<U,64> Chi;
array<vector<pair<int,int>>,2*JN> Utab;
array<vector<int>,16> Vtab;
array<int,2*JN> Umin;
array<int,16> Vmin;
struct Form{U q,phase;array<U,64> Q;};

int main(int argc,char**argv){
 assert(argc==4);
 int t=atoi(argv[1]),w=atoi(argv[2]),r=atoi(argv[3]),n=t-w,z=t-2*w;
 assert(0<=w&&2*w<=t&&2<=r&&r<=6&&0<=z&&z<JN&&8<=t&&t<=32&&(t%2==0));
 int costmax=100-2*t-32;
 auto table=[&](int Q,int j)->vector<pair<int,int>>&{return Utab[Q*JN+j];};
 for(int active=0;active<=1;active++){
  vector<int>L=active?vector<int>{-3,-1,1,3}:vector<int>{-2,0,2};
  for(int a:L)for(int b:L)for(int c:L)for(int d:L){
   int j=abs(a+b+c+d);
   if(j>=JN)continue;
   int h=(a==0)+(b==0)+(c==0)+(d==0),k=(abs(a)==1)+(abs(b)==1)+(abs(c)==1)+(abs(d)==1);
   table(active,j).emplace_back(h+2*k,h);
  }
  for(int j=0;j<JN;j++){
   auto &L=table(active,j);sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
   Umin[active*JN+j]=L.empty()?100:L[0].first;
  }
 }
 const vector<int>L{-14,-6,2,10};
 for(int a:L)for(int b:L)for(int c:L)for(int d:L){
  int y=(a+b+c+d)/4;
  int k=(a==-6||a==2)+(b==-6||b==2)+(c==-6||c==2)+(d==-6||d==2);
  Vtab[(y+14)/2].push_back(k);
 }
 for(int j=0;j<16;j++){
  auto &L=Vtab[j];sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
  Vmin[j]=L.empty()?100:L[0];
 }
 array<int,64> cross{};
 unsigned pmask=0;
 for(int x=0;x<64;x++){
  int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++){
   if(x>>i&1&&x>>j&1)cross[x]|=1u<<k;
   if(i<r&&j<r)pmask|=1u<<k;
  }
  for(int a=0;a<64;a++)if(popcount(unsigned(a&x))&1)Chi[a]|=1ull<<x;
 }
 set<unsigned> seen;
 vector<Form> forms;
 for(unsigned u=0;u<(1u<<15);u++){
  if(seen.count(u&pmask))continue;
  array<int,6> g{};int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if(u>>k&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  U image=0,q=0,p=0;
  for(int b=0;b<64;b++){
   int a=0;for(int i=0;i<6;i++)a|=(popcount(unsigned(b&g[i]))&1)<<i;
   image|=1ull<<a;
   if(popcount(u&unsigned(cross[b]))&1){q|=1ull<<b;p|=1ull<<a;}
  }
  if(image!=~0ull)continue;
  seen.insert(u&pmask);
  bool negative=popcount(q)>32;
  Form A{q,negative?~p:p,{}};
  for(int s=0;s<64;s++)for(int a=0;a<64;a++)
   if(((p>>(a^s))&1)^!negative)A.Q[s]|=1ull<<a;
  for(U b:A.Q)assert(popcount(b)==36);
  forms.push_back(A);
 }
#ifdef __AVX512BW__
 // Walsh characters in 64 signed-byte lanes; all transforms have
 // range [-32,32], so signed-byte addition is exact here.
 __m512i char1[64],char2[64];
 for(int x=0;x<64;x++){
  U mask=0;for(int a=0;a<64;a++)if(Chi[a]>>x&1)mask|=1ull<<a;
  char1[x]=_mm512_mask_blend_epi8(mask,_mm512_set1_epi8(1),_mm512_set1_epi8(-1));
  char2[x]=_mm512_add_epi8(char1[x],char1[x]);
 }
#endif
 cerr<<"restricted polar forms "<<forms.size()<<endl;
 // The scalar menus are Cartesian products: U contributes (cost,zero count)
 // and V independently contributes its low count. The exact scalar
 // feasibility factors, joined only by the target costs for each m.
 constexpr int UN=2*JN;
 using UHist=array<uint8_t,UN>;
 map<UHist,U> uc;
 auto u_reachable=[&](const UHist& H)->U{
  auto f=uc.find(H);if(f!=uc.end())return f->second;
  array<U,3>D{1,0,0};
  const U lim=(1ull<<(costmax+1))-1;
  for(int q=0;q<2;q++)for(int j=0;j<=z;j+=2){
   const auto &L=table(q,j);
   if(H[q*JN+j]&&L.empty()){uc.emplace(H,0);return 0;}
   for(int i=0;i<H[q*JN+j];i++){
    array<U,3>X{};
    for(auto [c,h]:L)for(int k=0;k<3;k++)X[min(2,k+h)]|=(D[k]<<c)&lim;
    D=X;
   }
  }
  uc.emplace(H,D[2]);return D[2];
 };
 map<int,set<Y>> result;
 long long initial=0,rootOK=0,prefilter=0;
 for(U S,s;cin>>S>>s;){
  assert(s==0&&popcount(S)==n);
  vector<pair<U,unsigned>> choices;
  // For the modulo-three screen a marked coefficient 2 is -1.
  // Thus its Walsh support depends only on the XOR of the form
  // signs and the marked-site bits, not on the two inputs separately.
  assert(n<=32);
  const auto pack=[&](U a){
#ifdef __BMI2__
   return unsigned(_pext_u64(a,S));
#else
   unsigned b=0,k=0;
   for(U x=S;x;x&=x-1,k++)b|=unsigned(bool(a&(x&-x)))<<k;
   return b;
#endif
  };
  array<unsigned,64> C{};
  for(int a=0;a<64;a++)C[a]=pack(Chi[a]);
  // Quotient the sign table by all affine characters restricted to S.
  // These change Walsh signs/placements, not ternary support size.
  const unsigned full=(n==32?~0u:(1u<<n)-1);
  array<unsigned,32> basis{};
  auto normal=[&](unsigned x){
   for(int i=n-1;i>=0;i--)if((x>>i&1)&&basis[i])x^=basis[i];
   return x;
  };
  unsigned piv=0;
  auto add=[&](unsigned x){
   x=normal(x);
   if(x){int i=bit_width(x)-1;basis[i]=x;piv|=1u<<i;}
  };
  add(full);for(int j=0;j<6;j++)add(C[1<<j]);
  assert(popcount(piv)==r+1);
  const unsigned freeMask=full^piv;
  // Enumerate exactly the good cosets before pairing them with marks.
  // Sparsity of the good set avoids scanning rejected (marks,form)
  // pairs; neither the affine support nor the form bank changes.
  vector<unsigned> P;
#ifdef __AVX512BW__
  vector<pair<int,unsigned>> free;
  __m512i ws=_mm512_setzero_si512();
  unsigned k=0;
  for(U x=S;x;x&=x-1,k++){
   int v=countr_zero(x);
   ws=_mm512_add_epi8(ws,char1[v]);
   if(freeMask>>k&1)free.emplace_back(v,1u<<k);
  }
  unsigned qcode=0;
  for(unsigned j=0;j<(1u<<free.size());j++){
   if(j){
    auto [x,bit]=free[countr_zero(j)];
    if(qcode&bit)ws=_mm512_add_epi8(ws,char2[x]);
    else ws=_mm512_sub_epi8(ws,char2[x]);
    qcode^=bit;
   }
   auto A=_mm512_abs_epi8(ws);U zero=0;
   for(int j=(n&1)?3:0;j<=n;j+=6)zero|=_mm512_cmpeq_epi8_mask(A,_mm512_set1_epi8(j));
   if(64-popcount(zero)<=48-t)P.push_back(qcode);
  }
#else
  for(unsigned s=freeMask;;s=(s-1)&freeMask){
   int q=0;
   for(unsigned a:C){
    q+=(n-2*popcount(s^a))%3!=0;
    if(q>48-t)break;
   }
   if(q<=48-t)P.push_back(s);
   if(!s)break;
  }
#endif
  if(P.empty())continue;
  function<void(U,int,U)> choose=[&](U E,int k,U B){
   if(!k){choices.emplace_back(B,normal(pack(B)));return;}
   for(;E;E&=E-1){if(popcount(E)<k)break;U q=E&-E;choose(E^q,k-1,B|q);}
  };
  choose(S,w,0);
  using FormBank=vector<const Form*>;
  map<U,FormBank> eq;
  for(const auto &F:forms)eq[F.q&S].push_back(&F);
  initial+=forms.size()*choices.size();
  vector<vector<pair<U,const FormBank*>>> byCoset(1u<<popcount(freeMask));
  auto index=[&](unsigned s){
#ifdef __BMI2__
   return _pext_u32(s,freeMask);
#else
   unsigned j=0,id=0;
   for(unsigned x=freeMask;x;x&=x-1,j++)id|=unsigned(bool(x&-x&s))<<j;
   return id;
#endif
  };
  for(const auto&[sig,bank]:eq){
   unsigned v=normal(pack(sig));
   byCoset[index(v)].emplace_back(sig,&bank);
  }
  vector<unsigned> good;good.reserve(P.size());
  for(unsigned p:P)good.push_back(index(p));
  struct DeletionBank {array<U,7>B; int base;};
  auto deletions=[&](U Z){
   vector<DeletionBank> out;
   vector<int> outside;
   if(Z){
    int x0=countr_zero(Z);
    U span=1ull<<x0;
    for(U X=Z;X;X&=X-1){
     int x=countr_zero(X);
     if(span>>x&1){if(x!=x0)outside.push_back(x);continue;}
     int v=x^x0;U added=0;
     for(U K=span;K;K&=K-1)added|=1ull<<(countr_zero(K)^v);
     span|=added;
    }
   }
#ifdef __AVX512BW__
   __m512i ws=_mm512_setzero_si512();
   for(U x=Z;x;x&=x-1)ws=_mm512_add_epi8(ws,char1[countr_zero(x)]);
   unsigned code=0;
#endif
   for(unsigned s=0;s<(1u<<outside.size());s++){
    array<U,7>B{};
#ifdef __AVX512BW__
    if(s){
     unsigned k=countr_zero(s);const int x=outside[k];
     if(code>>k&1)ws=_mm512_add_epi8(ws,char2[x]);
     else ws=_mm512_sub_epi8(ws,char2[x]);
     code^=1u<<k;
    }
    auto A=_mm512_abs_epi8(ws);
    if(_mm512_cmpgt_epi8_mask(A,_mm512_set1_epi8(12)))continue;
    for(int j=0;j<7;j++)B[j]=_mm512_cmpeq_epi8_mask(A,_mm512_set1_epi8(2*j));
#else
    U sign=0;for(size_t j=0;j<outside.size();j++)if(s>>j&1)sign|=1ull<<outside[j];
    bool valid=true;
    for(int a=0;a<64;a++){
     int v=abs(z-2*popcount(Z&(sign^Chi[a])))/2;
     if(v>6){valid=false;break;}
     B[v]|=1ull<<a;
    }
    if(!valid)continue;
#endif
    const int forced=popcount(B[5]|B[6]);if(forced>36)continue;
    // All costs with >8 force activity. For the rest, assign the
    // remaining active sites greedily by their local cost difference.
    const int base=popcount(B[1]|B[3])+2*popcount(B[5]);
    int left=36-forced-popcount(B[3]), lower=base-popcount(B[3]);
    if(left<0){lower-=left;left=0;}
    left=max(0,left-popcount(B[0]));
    int one=min(left,popcount(B[1]));lower+=one;left-=one;
    lower+=2*left;
    if(lower>costmax)continue;
    out.push_back({B,base});
   }
   return out;
  };
  // Within this marked support, every Gram form uses the same
  // signed deletion spectra. Generate them once, only if needed.
  for(auto [marks,u]:choices){
   unique_ptr<vector<DeletionBank>> D;
   const unsigned id=index(u);
#ifdef __AVX512BW__
   __m512i wsStart=_mm512_setzero_si512();
   for(U B=S;B;B&=B-1)wsStart=_mm512_add_epi8(wsStart,char1[countr_zero(B)]);
   for(U B=marks;B;B&=B-1)wsStart=_mm512_add_epi8(wsStart,char1[countr_zero(B)]);
#endif
   for(unsigned g:good)for(const auto &[sig,fb]:byCoset[id^g]){
   const auto& bank=*fb;
#ifdef __AVX512BW__
   auto ws=wsStart;
   for(U B=sig;B;B&=B-1)ws=_mm512_sub_epi8(ws,char2[countr_zero(B)]);
   for(U B=sig&marks;B;B&=B-1)ws=_mm512_sub_epi8(ws,char2[countr_zero(B)]);
   if(_mm512_cmpgt_epi8_mask(_mm512_abs_epi8(ws),_mm512_set1_epi8(18)))continue;
   const U high=_mm512_cmpgt_epi8_mask(ws,_mm512_set1_epi8(6));
   const U low=_mm512_cmpgt_epi8_mask(_mm512_set1_epi8(-6),ws);
   array<int8_t,64> W{};
   _mm512_storeu_si512(W.data(),ws);
#else
   Y W{};U high=0,low=0;bool over=false;
   for(int a=0;a<64;a++){
    U E=sig^Chi[a];int v=t-2*(popcount(S&E)+popcount(marks&E));
    W[a]=v;over|=abs(v)>18;
    if(v>6)high|=1ull<<a;
    if(v< -6)low|=1ull<<a;
   }
   if(over)continue;
#endif
   for(const auto *form:bank){
   const auto&F=*form;
   if((F.phase&high)||(~F.phase&low))continue;
   Y y{};int m0=0;
   for(int a=0;a<64;a++){
    y[a]=-8+((F.phase>>a&1)?-W[a]:W[a]);
    assert(-14<=y[a]&&y[a]<=10);
    m0+=Vmin[(y[a]+14)/2];
   }
   m0=max(m0,16);
   while((t+m0)%4)m0++;
   if(m0+t>48)continue;
   constexpr U ONE=1;
   U vm=ONE;
   for(int a=0;a<64;a++){
    U next=0;for(int v:Vtab[(y[a]+14)/2])next|=vm<<v;vm=next;
   }
   U M=0;
   for(int m=m0;m+t<=48;m+=4)if(vm>>m&1)M|=ONE<<m;
   if(!M)continue;
   rootOK++;
   if(!D)D=make_unique<vector<DeletionBank>>(deletions(S^marks));
   for(const auto &[B,base]:*D){
    const U required=B[5]|B[6];
    for(int rel=0;rel<64;rel++){
     U mask=F.Q[rel];
     if(required&~mask)continue;
     int c=base+popcount(B[1]&mask)-popcount(B[3]&mask)+2*popcount((B[2]|B[4])&mask);
     if(c>100-2*(t+m0))continue;
     UHist H{};
     for(int j=0;j<7;j++)if(B[j]){
      H[JN+2*j]=popcount(B[j]&mask);H[2*j]=popcount(B[j])-H[JN+2*j];
     }
     prefilter++;
     U C=u_reachable(H);
     for(U R=M;R;R&=R-1){
      int m=countr_zero(R);
      if(C>>(100-2*(t+m))&1)result[m].insert(y);
     }
    }
   }
  }
 }
 }
 }
 cerr<<initial<<" roots, "<<rootOK<<" mean-cap, "<<prefilter<<" scalar prefilter, "<<uc.size()<<" histograms"<<endl;
 for(auto &[m,B]:result){
  cerr<<"m "<<m<<" "<<B.size()<<" ordered mean profiles"<<endl;
  for(auto y:B){cout<<m;for(int a:y)cout<<' '<<a;cout<<'\n';}
 }
}
