#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef __AVX512BW__
#include <immintrin.h>
#endif
using namespace std;
using U=uint64_t;
int main(){
 array<U,64> chi{};
 for(int i=0;i<64;i++)for(int x=0;x<64;x++)if(popcount(unsigned(i&x))&1)chi[i]|=1ull<<x;
 map<int,set<U>> R;U tests=0,keep=0,rows=0;
 for(U one,two,three;cin>>one>>two>>three;){
  assert(!(one&two)&&!(one&three)&&!(two&three));
  U M=one|two|three;array<unsigned,7>B{};unsigned energy=popcount(one)+4*popcount(two)+9*popcount(three);
  assert(energy%4==0);int z=energy/4;
  vector<int> X;array<int,64>Y{};rows++;
#if defined(__AVX512BW__)
  __m512i ws=_mm512_setzero_si512(),diff[64];
#endif
  for(U s=M;s;s&=s-1){
   int i=countr_zero(s);unsigned v=64|i;
   for(int j=6;j>=0;j--)if(v>>j&1){if(B[j])v^=B[j];else{B[j]=v;break;}}
   if(!v)X.push_back(i);
   int c=1+bool((two|three)>>i&1)+bool(three>>i&1);
   Y[i]=c;
#if defined(__AVX512BW__)
   auto row=_mm512_mask_blend_epi8(chi[i],_mm512_set1_epi8(c),_mm512_set1_epi8(-c));
   ws=_mm512_add_epi8(ws,row);diff[i]=_mm512_add_epi8(row,row);
#endif
  }
  U I=1ull<<X.size(),s=0;tests+=I;
  for(U k=0;k<I;k++){
   if(k){
    int j=countr_zero(k),i=X[j];
#if defined(__AVX512BW__)
    if(s>>j&1)ws=_mm512_add_epi8(ws,diff[i]);else ws=_mm512_sub_epi8(ws,diff[i]);
#endif
    s^=1ull<<j;
   }
   U pat=0;
#if defined(__AVX512BW__)
   auto a=_mm512_abs_epi8(ws);pat=_mm512_cmpeq_epi8_mask(a,_mm512_set1_epi8(16));
   if((pat|_mm512_cmpeq_epi8_mask(a,_mm512_setzero_si512()))!=~0ull)continue;
#else
   auto V=Y;for(U d=s;d;d&=d-1)V[X[countr_zero(d)]]*=-1;
   for(int p=1;p<64;p*=2)for(int i=0;i<64;i++)if(!(i&p)){int a=V[i],b=V[i|p];V[i]=a+b;V[i|p]=a-b;}
   bool ok=true;for(int i=0;i<64;i++)if(abs(V[i])==16)pat|=1ull<<i;else if(V[i]){ok=false;break;}
   if(!ok)continue;
#endif
   assert(popcount(pat)==z);++keep;R[z].insert(pat);
  }
 }
 cerr<<"spectra "<<rows<<" sign tests "<<tests<<" accepted "<<keep<<endl;
 for(auto &[z,K]:R)for(U s:K)cout<<z<<' '<<s<<'\n';
}
