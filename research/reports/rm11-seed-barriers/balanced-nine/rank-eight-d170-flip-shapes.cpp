#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
int k,r,N;
std::vector<unsigned> S;
std::map<int,long long> hist,filtered,filtered2,filtered3;
int occ[256];
int choose2(int a){return a*(a-1)/2;}
std::array<int,256> H;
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
void walk(int a){
 if((int)S.size()==k) {
   int w=0;
   for(int x=0;x<N;x++)w+=H[x]%3!=0;
   const int size=w*(256/N);
   ++hist[size];
   const int m=25-k, req=size-(H[0]%3!=0);
   if(req>choose2(m))return;
   for(int x=0;x<N;x++)occ[x]=H[x]%3!=0;
   for(int stride=1;stride<N;stride*=2)
    for(int a=0;a<N;a+=2*stride)for(int j=0;j<stride;j++){
     const int u=occ[a+j],v=occ[a+j+stride];
     occ[a+j]=u+v;occ[a+j+stride]=u-v;
    }
   auto valid=[&](int cross) {
      for(int i=1;i<=m/2;i++)
       if(i*(m-i)>=cross && choose2(i)+choose2(m-i)>=req-cross && (cross!=0 || i!=1))
          return true;
      return false;
   };
   for(int x=1;x<N;x++)if(!valid((w-occ[x])*(256/N)/2))return;
   if(r<8&&!valid(size/2))return;
   ++filtered[size];
   // Cover all codimension-two quotients. Fourier support of F is
   // uniformly replicated across the annihilator of its affine span.
   std::array<int,256> ft{};
   for(int x=0;x<N;x++)ft[x]=occ[x]*(256/N);
   auto possible=[&](const std::array<int,4>& W) {
     constexpr int p[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
     for(int a=0;a<=m;a++)for(int b=0;b<=m-a;b++)for(int c=0;c<=m-a-b;c++){
       int d=m-a-b-c;
       const int v[]={a,b,c,d};
       if((a>0)+(b>0)+(c>0)+(d>0)<3)continue;
       if(choose2(a)+choose2(b)+choose2(c)+choose2(d)<W[0]-(H[0]%3!=0))continue;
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
   ++filtered2[size];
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
   for(auto W:order)if(!occupancy3(W,m,H[0]%3!=0,v,0,m))return;
   ++filtered3[size];

   return;
 }
 for(;a<N;a++)if(std::popcount(unsigned(a))>=2){
   S.push_back(a);
   for(int x=0;x<N;x++)H[x]+=1-2*(std::popcount(unsigned(a&x))&1);
   walk(a+1);
   for(int x=0;x<N;x++)H[x]-=1-2*(std::popcount(unsigned(a&x))&1);
   S.pop_back();
 }
}
int main(){
 const std::map<std::pair<int,int>,std::map<int,long long>> expected={
   {{2,1},{{128,1}}},{{4,2},{{64,1}}},{{6,3},{{96,6}}},
   {{8,3},{{32,1}}},{{8,6},{{116,1}}}
 };
 long long shapes=0, live=0;
 for(int kk:{2,4,6,8,10}){
    k=kk;
    for(r=0;r<k&&r<=8;r++){
        N=1<<r;if(N<k)continue;
        S={0};for(int j=0;j<r;j++)S.push_back(1u<<j);
        for(int x=0;x<N;x++)H[x]=r+1-2*std::popcount(unsigned(x));
        hist.clear();filtered.clear();filtered2.clear();filtered3.clear();walk(0);
        assert(!hist.empty());
        auto it=expected.find({k,r});
        if(it==expected.end())assert(filtered3.empty());
        else assert(filtered3==it->second);
        for(auto [w,n]:hist)shapes+=n;
        for(auto [w,n]:filtered3)live+=n;
        std::printf("%d %d:",k,r);
        for(const auto *table:{&hist,&filtered,&filtered2,&filtered3}){
            std::printf(" ->");
            for(auto [w,n]:*table)std::printf(" %d:%lld",w,n);
        }
        std::puts("");
    }
 }
 std::printf("Normalized sets: %lld; surviving sets: %lld.\n",shapes,live);
}
