// Enumerate support weights of F3-Walsh transforms with small prescribed
// support. After selecting an affine basis and factoring one character, the
// support is 0,e_1,...,e_r and E extra points. Signs on the affine basis can
// all be made positive by a frequency-affine phase. For large r, quotient
// the E extra columns further by permutations of the r spatial coordinates.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <map>
#include <vector>

using U=std::uint64_t;
struct Vec { std::array<U,4> p{},m{}; };
int K,r,E,words,N,cols[16];
Vec chr[256],base;
std::set<int> weights;
long long leaves;
U mask_last;
std::map<std::vector<int>,long long> hist;
const int cases[][4]={{14,7,104,8},{14,7,104,10},{14,7,104,12},{14,7,104,14},{14,7,104,16},{14,7,110,8},{14,7,110,10},{14,7,110,12},{14,7,110,14},{14,7,116,8},{14,7,116,10},{14,7,116,12},{14,7,122,8},{14,7,122,10},{14,7,128,8},{14,8,101,5},{14,8,101,7},{14,8,101,9},{14,8,101,11},{14,8,101,13},{14,8,101,15},{14,8,101,17},{14,8,104,4},{14,8,104,6},{14,8,104,8},{14,8,104,10},{14,8,104,12},{14,8,104,14},{14,8,104,16},{14,8,107,1},{14,8,107,3},{14,8,107,5},{14,8,107,7},{14,8,107,9},{14,8,107,11},{14,8,107,13},{14,8,107,15},{14,8,110,0},{14,8,110,2},{14,8,110,4},{14,8,110,6},{14,8,110,8},{14,8,110,10},{14,8,110,12},{14,8,110,14},{14,8,113,1},{14,8,113,3},{14,8,113,5},{14,8,113,7},{14,8,113,9},{14,8,113,11},{14,8,113,13},{14,8,116,0},{14,8,116,2},{14,8,116,4},{14,8,116,6},{14,8,116,8},{14,8,116,10},{14,8,116,12},{14,8,119,1},{14,8,119,3},{14,8,119,5},{14,8,119,7},{14,8,119,9},{14,8,119,11},{14,8,122,0},{14,8,122,2},{14,8,122,4},{14,8,122,6},{14,8,122,8},{14,8,122,10},{14,8,125,1},{14,8,125,3},{14,8,125,5},{14,8,125,7},{14,8,125,9},{14,8,128,0},{14,8,128,2},{14,8,128,4},{14,8,128,6},{14,8,128,8},{14,8,131,1},{14,8,131,3},{14,8,131,5},{14,8,131,7},{14,8,134,0},{14,8,134,2},{14,8,134,4},{14,8,134,6},{14,8,137,1},{14,8,137,3},{14,8,137,5},{14,8,140,0},{14,8,140,2},{14,8,140,4},{14,8,143,1},{14,8,143,3},{14,8,146,0},{14,8,146,2},{14,8,149,1},{14,8,152,0}};
std::vector<std::pair<int,int>> configs[257];
bool list_m12;
long long shortlist=0;
Vec add(Vec a,const Vec& b,bool neg){
 for(int z=0;z<words;z++){
  const U full=(z+1==words)?mask_last:~U(0);
  const U zero=full&~(a.p[z]|a.m[z]);
  const U p=neg?b.m[z]:b.p[z],m=neg?b.p[z]:b.m[z];
  const auto pos=(a.m[z]&m)|(zero&p);
  const auto minus=(a.p[z]&p)|(zero&m);
  a.p[z]=pos;a.m[z]=minus;
 }
 return a;
}
void signs(int j,const Vec& w,int negative=0){
 if(j==E){
  int s=0;for(int i=0;i<words;i++)s+=std::popcount(w.p[i]|w.m[i]);
  weights.insert(s*(256/N));++leaves;
  int ww=s*(256/N);
  if(!configs[ww].empty()) {
   std::array<int,256> h{};
   for(int x=0;x<N;x++){
    int v=1+r-2*std::popcount(unsigned(x));
    for(int i=0;i<E;i++)v+=1-2*((std::popcount(unsigned(cols[i]&x))^(negative>>i))&1);
    h[x]=(v%3+4)%3-1;
   }
   for(int x=N;x<256;x++)h[x]=h[x&(N-1)];
   for(int b=1;b<256;b*=2)for(int x=0;x<256;x++)if(!(x&b)){
      int y=h[x],z=h[x|b];h[x]=y+z;h[x|b]=y-z;
   }
   std::array<int,257> counts{};
   for(int x:h)++counts[std::abs(x)];
   if(ww==128&&r==8&&counts[0]==98&&counts[4]==8&&counts[12]==120&&counts[16]==6&&counts[24]==24){
    std::printf("target");
    for(int j=0;j<E;j++)std::printf(" %d",cols[j]);
    std::printf(" %d\n",negative);
   }
   for(auto [w,cap]:configs[ww]) {
    if(counts[0]>(w%2?0:4*(16+2*w)))continue;
    bool valid=true;int classes[5]={};
    bool allowed[257]={};
    for(int s=-w;s<=w;s+=2)for(int y:{-6,2,10,18})allowed[std::abs(y-3*s)]=true;
    for(int a=0;a<=256;a++)if(counts[a]){
        if(!allowed[a]){valid=false;break;}
        classes[std::min(a%8,8-a%8)]+=counts[a];
    }
    if(!valid)continue;
    for(int c:classes)if(c%4)valid=false;
    if(!valid)continue;
    std::vector<int> key{K,r,ww,w};
    for(int a=0;a<=256;a++)if(counts[a]){key.push_back(a);key.push_back(counts[a]);}
    hist[key]++;
   }
  }
  return;
 }
 signs(j+1,add(w,chr[cols[j]],false),negative);signs(j+1,add(w,chr[cols[j]],true),negative|(1<<j));
}
void by_columns(int j,int x){
 if(j==E){signs(0,base);return;}
 for(;x<N;x++)if(std::popcount(unsigned(x))>=2){cols[j]=x;by_columns(j+1,x+1);}
}
void by_rows(int j,int prev,unsigned ties){
 if(j==r){
  for(int i=0;i<E;i++)if(std::popcount(unsigned(cols[i]))<2||(std::find(cols,cols+i,cols[i])!=cols+i))return;
  signs(0,base);return;
 }
 for(int row=prev;row<(1<<E);row++){
  if((unsigned(row)&~(unsigned(row)<<1))&ties)continue;
  for(int i=0;i<E;i++)if(row>>i&1)cols[i]|=1<<j;
  unsigned diff=unsigned(row)^(unsigned(row)<<1);
  by_rows(j+1,row,ties&~diff);
  for(int i=0;i<E;i++)cols[i]&=~(1<<j);
 }
}
int main(int argc,char** argv){
 assert(argc>=2&&argc<=4);
 if(argc==4){assert(std::strcmp(argv[3],"--list-m12")==0);list_m12=true;}
 K=std::atoi(argv[1]);assert(K==14);
 for(r=0;r<=8&&r<K;r++){
  if(argc>=3&&r!=std::atoi(argv[2]))continue;
  E=K-r-1;N=1<<r;words=(N+63)/64;mask_last=N<64?(U(1)<<N)-1:~U(0);
  if(N<K)continue;
  for(int a=0;a<N;a++){
   chr[a]={};
   for(int x=0;x<N;x++) {
    auto &b=(std::popcount(unsigned(a&x))&1)?chr[a].m:chr[a].p;
    b[x/64]|=U(1)<<(x%64);
   }
  }
  base=chr[0];for(int i=0;i<r;i++)base=add(base,chr[1<<i],false);
  for(auto& t:configs)t.clear();for(auto &c:cases)if(c[0]==K&&c[1]==r)configs[c[2]].push_back({c[3],18+3*c[3]});
  if(std::all_of(std::begin(configs),std::end(configs),[](const auto& x){return x.empty();}))continue;
  leaves=0;
  for(auto& x:cols)x=0;
  assert(r==7||r==8);by_rows(0,0,((1u<<E)-1)^1);
  std::printf("rank %d leaves %lld shortlist %lld\n",r,leaves,shortlist);
 }
 for(auto x:weights)std::printf("%d ",x);puts("");
 for(auto [k,n]:hist){std::printf("hist %lld",n);for(int x:k)std::printf(" %d",x);std::puts("");}
}
