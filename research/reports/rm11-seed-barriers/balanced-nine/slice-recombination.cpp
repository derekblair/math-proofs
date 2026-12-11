// Search all translations of all pairs of the extracted 8-variable magnitude
// spectra. A Walsh zero in a feasible pair immediately gives a balanced
// nine-variable function by output modulation at the zero frequency.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <map>
#include <string>
#include <vector>

using Spec=std::array<unsigned char,256>;
struct Slice{
 Spec w; std::array<unsigned char,256> order{};
 std::array<std::vector<unsigned char>,29> below;
 int seed,normal,side;
};
int main(int argc,char** argv){
 assert(argc==2);std::ifstream in(argv[1]);assert(in);
 std::vector<Slice> slices;
 std::map<Spec,int> unique;
 for(int i=0;i<5;i++){
  std::string h;in>>h;assert(h.size()==128);
  int signs[512];
  for(int x=0;x<512;x++){
   const char c=h[x/4];const int z=c<='9'?c-'0':c-'A'+10;
   signs[x]=(z>>(3-x%4)&1)?-1:1;
  }
  for(unsigned a=1;a<512;a++){
   const unsigned e=std::bit_floor(a);
   for(int k=0;k<2;k++){
    int w[256]={};
    for(unsigned j=0;j<256;j++){
     const unsigned perm=(j&(e-1))|((j&~(e-1))<<1);
     w[j]=signs[perm^((k^(std::popcount(perm&a)&1))?e:0)];
    }
    for(int b=1;b<256;b*=2)for(int j=0;j<256;j+=b*2)for(int x=j;x<j+b;x++){
      const int u=w[x],v=w[x+b];w[x]=u+v;w[x+b]=u-v;
    }
    Spec abs{};
    for(int j=0;j<256;j++){assert(std::abs(w[j])<=28&&w[j]%4==0);abs[j]=std::abs(w[j]);}
    if(!unique.emplace(abs,slices.size()).second)continue;
    Slice s{};s.w=abs;s.seed=i;s.normal=a;s.side=k;
    for(int x=0;x<256;x++) s.order[x]=x;
    std::stable_sort(s.order.begin(),s.order.end(),[&](auto x,auto y){return abs[x]>abs[y];});
    for(int x=0;x<256;x++)for(unsigned z=abs[x];z<=28;z++)s.below[z].push_back(x);
    slices.push_back(std::move(s));
   }
  }
 }
 std::printf("unique magnitude slices %zu\n",slices.size());std::fflush(stdout);
 long long pairs=0,translations=0,accept=0,balanced=0;
 int best=512;
 for(unsigned i=0;i<slices.size();i++){
  const auto& a=slices[i];
  const int peak=a.order[0],lim=28-a.w[peak];
  for(unsigned j=i;j<slices.size();j++){
   const auto& b=slices[j];
   if(a.w[0]%4!=b.w[0]%4)continue;
   ++pairs;
   for(unsigned x:b.below[lim]){
    const unsigned u=x^peak;
    ++translations;int k=1;
    for(;k<256;k++){
     unsigned aidx=a.order[k];
     if(a.w[aidx]+b.w[aidx^u]>28)break;
    }
    if(k<256)continue;
    ++accept;
    if(a.seed!=b.seed||a.normal!=b.normal||u)
       std::printf("CROSS %d %d %d / %d %d %d shift=%u\n",a.seed,a.normal,a.side,b.seed,b.normal,b.side,u);
    int z=0,gap=512;
    for(unsigned f=0;f<256;f++){
     const int d=std::abs(int(a.w[f])-int(b.w[f^u]));
     if(d==0){++z;std::printf("BALANCED %d %d %d / %d %d %d shift=%u freq=%u\n",
         a.seed,a.normal,a.side,b.seed,b.normal,b.side,u,f);}
     gap=std::min(gap,d);
    }
    if(z)++balanced;
    best=std::min(best,gap);
   }
  }
 }
 std::printf("pairs %lld prequalified translations %lld feasible %lld balanced %lld minimum equality gap %d\n",
             pairs,translations,accept,balanced,best);
}
