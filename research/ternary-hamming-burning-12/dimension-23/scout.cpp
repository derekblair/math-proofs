#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <cstdint>
#include <memory>
using V=std::array<int,3>;
#ifndef DIM
#define DIM 23
#endif
const int N=DIM, I=8,J=9,K=10,B=I*J*K;
constexpr int max_radius=(2*N)/3;
using Z=int64_t;
int types[5][3]={{0,0,0},{0,0,1},{0,1,0},{0,1,1},{0,1,2}};
int pack(int a,int b,int c){return (a*J+b)*K+c;}
int C[N+1][N+1]={};
std::vector<V> comps(int t){
 std::vector<V> a;for(int x=0;x<=t;++x)for(int y=0;y<=t-x;++y)a.push_back({x,y,t-x-y});return a;
}
Z multinom(const V &a){int sum=a[0]+a[1]+a[2];return Z(C[sum][a[0]])*C[sum-a[0]][a[1]];}
Z tails[max_radius+1];
struct Slice{
 int n,H;
 std::vector<V> hist;
 std::vector<Z> data;
 Z *ptr(int k,int u){return &data[(k*(n+1)+u)*H];}
 Slice(int d):n(d),hist(comps(d)){
  H=hist.size();data.resize(B*(d+1)*H);
  auto M=comps(d);
  for(auto &m:M){
   if(m[0]>=I||m[1]>=J||m[2]>=K)continue;
   int idx=pack(m[0],m[1],m[2]);
   for(int q=0;q<H;++q){
    auto h=hist[q];Z G[N+1]={};
    for(auto &a:comps(h[0])){
     if(a[0]>m[0]||a[1]>m[1]||a[2]>m[2])continue;
     for(auto &b:comps(h[1])){
      V c={m[0]-a[0]-b[0],m[1]-a[1]-b[1],m[2]-a[2]-b[2]};
      if(*std::min_element(c.begin(),c.end())<0)continue;
      G[a[0]+b[1]+c[2]]+=multinom(a)*multinom(b)*multinom(c);
     }
    }
    if(std::accumulate(G,G+(d+1),Z(0))!=multinom(m))std::abort();
    Z s=0;for(int u=d;u>=0;--u){s+=G[u];ptr(idx,u)[q]=s;}
   }
  }
  // Prefix in each of the three label-count capacities, in turn.
  for(int a=1;a<I;++a)for(int b=0;b<J;++b)for(int c=0;c<K;++c)
   for(int u=0;u<=d;++u)for(int q=0;q<H;++q)ptr(pack(a,b,c),u)[q]+=ptr(pack(a-1,b,c),u)[q];
  for(int a=0;a<I;++a)for(int b=1;b<J;++b)for(int c=0;c<K;++c)
   for(int u=0;u<=d;++u)for(int q=0;q<H;++q)ptr(pack(a,b,c),u)[q]+=ptr(pack(a,b-1,c),u)[q];
  for(int a=0;a<I;++a)for(int b=0;b<J;++b)for(int c=1;c<K;++c)
   for(int u=0;u<=d;++u)for(int q=0;q<H;++q)ptr(pack(a,b,c),u)[q]+=ptr(pack(a,b,c-1),u)[q];
 }
};
std::unique_ptr<Slice> pre[N+1];
std::array<int,5> counts{};
Z triple_profile(){
 Z f[B]={1},b[B]={};
 for(int t=0;t<5;++t)for(int n=0;n<counts[t];++n){
  std::fill(b,b+B,0);
  for(int i=0;i<I;++i)for(int j=0;j<J;++j)for(int k=0;k<K;++k){
   Z v=f[pack(i,j,k)];if(!v)continue;
   for(int s=0;s<3;++s){
    int a=i+(s==types[t][0]),c=j+(s==types[t][1]),d=k+(s==types[t][2]);
    if(a<I&&c<J&&d<K)b[pack(a,c,d)]+=v;
   }
  }
  std::copy(b,b+B,f);
 }
 return std::accumulate(f,f+B,Z(0));
}
using Wide=std::array<Z,B*(N+1)>;
long long c3=0,c3sur=0,c4=0,minremain=10000000000ll; Z maxa,maxb;
void go_special(int t,const Wide &A,Slice &S,int st){
 if(t==4){
  ++c4;
  Z w0[(N+2)*(N+1)/2]={},w1[(N+2)*(N+1)/2]={};
  for(int i=0;i<I;++i)for(int j=0;j<J;++j)for(int k=0;k<K;++k)for(int l=0;l<=st;++l){
   Z v=A[pack(i,j,k)*(N+1)+l];if(!v)continue;
   int base=pack(I-1-i,J-1-j,K-1-k),u=std::max(0,N-max_radius+3-l);
   if(u<=S.n){auto p=S.ptr(base,u);for(int z=0;z<S.H;++z)w0[z]+=v*p[z];}
   u=std::max(0,N-max_radius+4-l);
   if(u<=S.n){auto p=S.ptr(base,u);for(int z=0;z<S.H;++z)w1[z]+=v*p[z];}
  }
  maxa=std::max(maxa,*std::max_element(w0,w0+S.H));
  maxb=std::max(maxb,*std::max_element(w1,w1+S.H));
  return;
 }
 for(auto &h:comps(counts[t])){
  if(t==0&&h[2])continue;
  Wide f=A,g{};int size=st;
  for(int k0=0;k0<3;++k0)for(int p=0;p<h[k0];++p){
   g.fill(0);
   for(int i=0;i<I;++i)for(int j=0;j<J;++j)for(int k=0;k<K;++k)for(int l=0;l<=size;++l){
    Z v=f[pack(i,j,k)*(N+1)+l];if(!v)continue;
    for(int s=0;s<3;++s){
     int a=i+(s==types[t][0]),b=j+(s==types[t][1]),c=k+(s==types[t][2]),e=l+(s==k0);
     if(a<I&&b<J&&c<K)g[pack(a,b,c)*(N+1)+e]+=v;
    }
   }
   f=g;++size;
  }
  go_special(t+1,f,S,st+counts[t]);
 }
}
void run(){
 ++c3;
 Z m=triple_profile();
 if(m>tails[max_radius-3])return;
 ++c3sur;
 int d=counts[4];
  
 if(!pre[d])pre[d]=std::make_unique<Slice>(d);
 Wide f{};f[0]=1;maxa=maxb=0;
 long long start=c4;
 go_special(0,f,*pre[d],0);
 Z remain=m-maxa-maxb;
 minremain=std::min<long long>(minremain,remain);
 for(int z:counts)std::cout<<z<<' ';
 std::cout<<m<<' '<<maxa<<' '<<maxb<<' '<<remain<<" special reps "<<c4-start<<'\n';
 if(remain<=tails[max_radius-5])std::cout<<"SURVIVOR\n";
}
void recurse(int j,int n){
 if(j==4){counts[4]=n;run();return;}
 for(int a=0;a<=n;++a){counts[j]=a;recurse(j+1,n-a);}
}
int main(){
 for(int i=0;i<=N;++i){C[i][0]=C[i][i]=1;for(int j=1;j<i;++j)C[i][j]=C[i-1][j-1]+C[i-1][j];}
 Z v=0;for(int r=0;r<=max_radius;++r){v+=Z(C[N][r])*(1<<r);tails[r]=v+(r?tails[r-1]:0);}
 recurse(0,N);
 std::cout<<"checked "<<c3<<" triples; surviving triples "<<c3sur<<" special fourth/fifth reps "<<c4<<"; min residue "<<minremain<<" tail "<<tails[max_radius-5]<<'\n';
}
