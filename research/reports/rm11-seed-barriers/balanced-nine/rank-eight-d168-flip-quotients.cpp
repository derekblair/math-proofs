// Exact unsigned ternary flip spectra and quotient capacity checks at d=168.
#include <vector>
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
#include <set>
#include <map>

using U=std::uint64_t;
struct Vec { std::array<U,4> p{},m{}; };
int K,r,E,words,N,cols[16];
Vec chr[256],base;
std::set<int> weights;
long long leaves;
U mask_last;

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
long long pairpass,cutpass,p2,p3;
int choose2(int a){return a*(a-1)/2;}
bool occupancy3(const std::array<int,8>& W, int m, int zero, std::array<int,8>& v,int j,int rem){
 if(j<7){
   for(int i=0;i<=rem;i++){v[j]=i;if(occupancy3(W,m,zero,v,j+1,rem-i))return true;}
   return false;
 }
 v[7]=rem;
 for(unsigned a=1;a<8;a++){
  int n=0,cross=0,all=-zero;
  for(unsigned x=0;x<8;x++){
   if(std::popcount(a&x)&1){n+=v[x];cross+=W[x];}
   all+=W[x];
  }
  if(n==0||n==m||n*(m-n)<cross||choose2(n)+choose2(m-n)<all-cross
      ||(cross==0&&(n==1||n==m-1)))return false;
 }
 for(int x=0;x<8;x++){
   int n=0,max_missing=0;
   if(x==0){for(int a:v)n+=choose2(a);}
   else{
     for(int a=0;a<8;a++)if(a<(a^x)){
       const int A=v[a],B=v[a^x];n+=A*B;
       if(std::min(A,B)==1)max_missing=std::max(max_missing,std::max(A,B));
     }
   }
   const int need=W[x]-(x==0?zero:0);
   if(n<need||2*max_missing>n+need)return false;
 }
 return true;
}


void score(const Vec& w){
 int n=0;
 for(int i=0;i<words;i++)n+=std::popcount(w.p[i]|w.m[i]);
 n*=256/N;weights.insert(n);++leaves;
 if(leaves<=128){
   for(unsigned a=0;a<unsigned(N);a++){
     int direct=1+r-2*std::popcount(a);
     for(int i=0;i<E;i++)direct+=1-2*(std::popcount(a&unsigned(cols[i]))&1);
     assert(((direct%3)!=0)==(((w.p[a/64]|w.m[a/64])>>(a%64))&1));
   }
 }
 const int m=28-K, req=n-(K%3!=0);
 if(req>m*(m-1)/2)return;
 ++pairpass;
 int f[256]{};
 for(int a=0;a<N;a++)f[a]=((w.p[a/64]|w.m[a/64])>>(a%64))&1;
 for(int d=1;d<N;d*=2)for(int x=0;x<N;x+=2*d)for(int y=x;y<x+d;y++){
    int u=f[y],v=f[y+d];f[y]=u+v;f[y+d]=u-v;
 }
 auto okay=[&](int cross){
   for(int k=1;k<=m/2;k++)if(k*(m-k)>=cross&&m*(m-1)/2-k*(m-k)>=req-cross&&(cross||k>1))return true;
   return false;
 };
 for(int i=1;i<N;i++)if(!okay((n-f[i]*(256/N))/2))return;
 if(r<8&&!okay(n/2))return;
 ++cutpass;
 const int size=n,zero=(K%3!=0);
 std::array<int,256> ft{};
 for(int x=0;x<N;x++)ft[x]=f[x]*(256/N);
   auto possible=[&](const std::array<int,4>& W) {
     constexpr int p[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
     for(int a=0;a<=m;a++)for(int b=0;b<=m-a;b++)for(int c=0;c<=m-a-b;c++){
       int d=m-a-b-c;
       const int v[]={a,b,c,d};
       if((a>0)+(b>0)+(c>0)+(d>0)<3)continue;
       if(choose2(a)+choose2(b)+choose2(c)+choose2(d)<W[0]-(zero))continue;
       bool ok=true;
       for(int i=0;i<3&&ok;i++){
        const int A=v[p[i][0]], B=v[p[i][1]], C=v[p[i][2]], D=v[p[i][3]];
        if(A*B+C*D<W[i+1])ok=false;
        if(std::min(A,B)==1&&std::max(A,B)>W[i+1]+C*D)ok=false;
        if(std::min(C,D)==1&&std::max(C,D)>W[i+1]+A*B)ok=false;
       }
       if(ok)return true;
     }
     return false;
   };
   std::map<std::array<int,4>,bool> cache;
   for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if((a^b)>b){
     std::array<int,4> W{};
     for(int j=0;j<4;j++)
       W[j]=(size+(1-2*(j&1))*ft[a]+(1-2*(j>>1))*ft[b]+(1-2*((j^(j>>1))&1))*ft[a^b])/4;
     // Quotient nonzero labels are symmetric; cache by sorted triple.
     std::sort(W.begin()+1,W.end());
     if(cache.contains(W))continue;
     cache[W]=true;
     if(!possible(W))return;
   }
   ++p2;
   std::set<std::array<int,8>> counts;
   for(int a=1;a<256;a++)for(int b=a+1;b<256;b++)if((a^b)>b)
     for(int c=b+1;c<256;c++)if((a^c)>c&&(b^c)>c&&(a^b^c)>c){
       const int dirs[]={0,a,b,a^b,c,a^c,b^c,a^b^c};
       std::array<int,8> W{};
       for(int x=0;x<8;x++){
           W[x]=size;
           for(unsigned j=1;j<8;j++)W[x]+=(1-2*(std::popcount(unsigned(x)&j)&1))*ft[dirs[j]];
           assert(W[x]%8==0&&W[x]>=0);W[x]/=8;
       }
       counts.insert(W);
     }
   // Most restrictive patterns first.
   std::vector<std::array<int,8>> order(counts.begin(),counts.end());
   std::sort(order.begin(),order.end(),[](auto a,auto b){
       return *std::max_element(a.begin()+1,a.end())>*std::max_element(b.begin()+1,b.end());
   });
   std::array<int,8> v;
   for(auto W:order)if(!occupancy3(W,m,zero,v,0,m))return;
   ++p3;
   std::printf("survivor w=%d rank=%d Fourier weight=%d extras:",K,r,n);
   for(int j=0;j<E;j++)std::printf(" %d",cols[j]);
   std::puts("");
}
void by_columns(int j,int x,const Vec& v){
 if(j==E){score(v);return;}
 for(;x<N;x++)if(std::popcount(unsigned(x))>=2){cols[j]=x;by_columns(j+1,x+1,add(v,chr[x],false));}
}
void by_rows(int j,int prev){
 if(j==r){
  for(int i=0;i<E;i++)if(std::popcount(unsigned(cols[i]))<2||(std::find(cols,cols+i,cols[i])!=cols+i))return;
  Vec v=base;for(int i=0;i<E;i++)v=add(v,chr[cols[i]],false);score(v);return;
 }
 // Each row is an E-bit vector. Ordering these vectors is exhaustive
 // up to a permutation of coordinate names. Extra columns may then be
 // sorted by choosing their labelling to match the minimum encoding;
 // reordering rows can disturb column order, so don't filter on it.
 for(int row=prev;row<(1<<E);row++){
  for(int i=0;i<E;i++)if(row>>i&1)cols[i]|=1<<j;
  by_rows(j+1,row);
  for(int i=0;i<E;i++)cols[i]&=~(1<<j);
 }
}
int main(int argc,char** argv){
 assert(argc==2||argc==3);
 K=std::atoi(argv[1]);assert(K==7||K==9||K==11||K==13);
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
  leaves=0;pairpass=cutpass=p2=p3=0;weights.clear();
  for(auto& x:cols)x=0;
  if(r>=6&&E<=5)by_rows(0,0);else by_columns(0,1,base);
  if(K==13)assert(pairpass==0&&p3==0);
 if(K==11)assert(p2==0&&p3==0);
 if(K==9)assert(p3==(r==6?3:0));
 if(K==7)assert(p3==(r==4?25:r==5?6:0));
 std::printf("w=%d rank %d loops %lld min %d pairpass %lld cutpass %lld p2 %lld p3 %lld\n",K,r,leaves,*weights.begin(),pairpass,cutpass,p2,p3); std::fflush(stdout);
 }
}
