#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
constexpr int P=251, N=8;
struct Rec { uint64_t key; uint32_t w; } __attribute__((packed));
static_assert(sizeof(Rec)==12);
using Mat = std::array<uint8_t,28>;
constexpr int at(int i,int j){return i*(15-i)/2+j-i-1;}
int weights[3][7]={{0},{1,1,1,1,1,1,1},{3,5,11,17,37,67,101}};
Mat extend(const Mat& m,int c,bool minus){
 if(!c)return m;
 Mat r=m;
 for(int i=0;i<N-1;i++){
  for(int j=i+1;j<N;j++){
   int prev=j==i+1?1:(minus?r:m)[at(i,j-1)];
   int x=m[at(i,j)]+(minus?-1:1)*prev*weights[c][j-1];
   r[at(i,j)]=uint8_t((x%P+P)%P);
  }
 }
 return r;
}
Mat word(uint32_t w,int len){
 int first=int(w>>(len-1));
 Mat m=extend(Mat{},first,false);
 for(int k=1;k<len;k++){
  int z=(w>>(len-1-k))&1;
  first=(first+1+z)%3;
  m=extend(m,first,k%2);
 }
 return m;
}
uint64_t digest(const Mat& m){
 uint64_t h=14695981039346656037ULL;
 for(auto b:m){h^=b;h*=1099511628211ULL;}
 return h;
}
void go(std::vector<Rec>& a,const Mat& m,int c,int k,int len,uint32_t w){
 if(k==len){a.push_back({digest(m),w});return;}
 for(int j=0;j<2;j++){
  int next=(c+1+j)%3;
  go(a,extend(m,next,k%2),next,k+1,len,(w<<1)|j);
 }
}
int main(int argc,char**argv){
 int h=argc>1?std::atoi(argv[1]):22;
 assert(h>=2&&h<=27);
 if(argc==9)for(int i=0;i<7;i++){weights[2][i]=std::atoi(argv[2+i]); assert(weights[2][i]>=1&&weights[2][i]<P);}
 std::vector<Rec> v;
 v.reserve(3u<<(h-1));
 for(int c=0;c<3;c++)go(v,extend(Mat{},c,false),c,1,h,c);
 assert(v.size()==(3u<<(h-1)));
 for(auto i:{0ul,1ul,v.size()/3,v.size()-2,v.size()-1})assert(digest(word(v[i].w,h))==v[i].key);
 std::sort(v.begin(),v.end(),[](const Rec& a,const Rec& b){return a.key<b.key || (a.key==b.key&&a.w<b.w);});
 uint64_t collisions=0, groups=0, maxrun=1;
 for(size_t k=1,j=0;k<=v.size();++k){
  if(k<v.size()&&v[k].key==v[j].key)continue;
  size_t run=k-j;
  if(run>1){
   std::vector<std::pair<Mat,uint32_t>> exact;
   for(size_t r=j;r<k;r++){const uint32_t id=v[r].w; exact.emplace_back(word(id,h),id);}
   std::sort(exact.begin(),exact.end());
   for(size_t lo=0,hi;lo<exact.size();lo=hi){
    hi=lo+1;while(hi<exact.size()&&exact[lo].first==exact[hi].first)++hi;
    size_t run2=hi-lo;
    if(run2<2)continue;
    ++groups; collisions+=(run2*(run2-1))/2;maxrun=std::max(maxrun,uint64_t(run2));
    for(size_t r=lo;r<hi;r++)std::cout<<(r>lo?" ":"")<<exact[r].second;
    std::cout<<"\n";
   }
  }
  j=k;
 }
 std::cerr<<"h="<<h<<" paths="<<v.size()<<" groups="<<groups<<" pairs="<<collisions<<" maxrun="<<maxrun<<"\n";
}
