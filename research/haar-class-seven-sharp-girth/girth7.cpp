#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
constexpr int P=251, N=8;
struct Rec { std::array<uint8_t,28> v; uint32_t w; };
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
void go(std::vector<Rec>& a,const Mat& m,int c,int k,int len,uint32_t w){
 if(k==len){a.push_back({m,w});return;}
 for(int j=0;j<2;j++){
  int next=(c+1+j)%3;
  go(a,extend(m,next,k%2),next,k+1,len,(w<<1)|j);
 }
}
int main(int argc,char**argv){
 int h=argc>1?std::atoi(argv[1]):22;
 assert(h>=2&&h<=24);
 if(argc==9)for(int i=0;i<7;i++){weights[2][i]=std::atoi(argv[2+i]); assert(weights[2][i]>=1&&weights[2][i]<P);}
 std::vector<Rec> v;
 v.reserve(3u<<(h-1));
 for(int c=0;c<3;c++)go(v,extend(Mat{},c,false),c,1,h,c);
 assert(v.size()==(3u<<(h-1)));
 for(auto i:{0ul,1ul,v.size()/3,v.size()-2,v.size()-1})assert(word(v[i].w,h)==v[i].v);
 std::sort(v.begin(),v.end(),[](const Rec& a,const Rec& b){return a.v<b.v || (a.v==b.v&&a.w<b.w);});
 uint64_t collisions=0, groups=0, maxrun=1;
 for(size_t k=1,j=0;k<=v.size();++k){
  if(k<v.size()&&v[k].v==v[j].v)continue;
  size_t run=k-j;
  if(run>1){
   ++groups; collisions+=(run*(run-1))/2;maxrun=std::max(maxrun,uint64_t(run));
   for(size_t r=j;r<k;r++)std::cout<<(r>j?" ":"")<<v[r].w;
   std::cout<<"\n";
  }
  j=k;
 }
 std::cerr<<"h="<<h<<" paths="<<v.size()<<" groups="<<groups<<" pairs="<<collisions<<" maxrun="<<maxrun<<"\n";
}
