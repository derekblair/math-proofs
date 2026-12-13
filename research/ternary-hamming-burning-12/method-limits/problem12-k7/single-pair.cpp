#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
using N=std::int64_t;
std::array<std::array<N,31>,31> c;
N multi(std::array<int,3> a){return c[a[0]+a[1]+a[2]][a[0]]*c[a[1]+a[2]][a[1]];}
int firstBand(std::array<int,3> const& h,int k){
  int i=1;for(auto v:h)i=std::max({i,k+1-v,v-k});return i;
}
int main(int argc,char**argv){
  const int k=argc>1?std::atoi(argv[1]):7,n=3*k+1;
  assert(k>=1 && n<=30);
  for(int i=0;i<=n;++i){
    c[i][0]=c[i][i]=1;for(int j=1;j<i;++j)c[i][j]=c[i-1][j-1]+c[i-1][j];
  }
  const std::array<int,3> b{k+1,k,k};
  N pairmin=multi(b), worst[32]={};
  std::array<int,3> pairminprofile{};
  for(int p=0;p<=n;++p)for(int q=0;p+q<=n;++q){
    const std::array<int,3> P={p,q,n-p-q}; N small[32]={}, pair=0, size=0;
    for(int x=0;x<=p&&x<=b[0];++x)for(int y=0;x+y<=p&&y<=b[1];++y){
      std::array<int,3> A{x,y,p-x-y};if(A[2]>b[2])continue;
      for(int xx=0;xx<=q&&xx<=b[0]-A[0];++xx)for(int yy=0;xx+yy<=q&&yy<=b[1]-A[1];++yy){
        std::array<int,3> B{xx,yy,q-xx-yy};if(B[2]>b[2]-A[2])continue;
        std::array<int,3> C;
        for(int s=0;s<3;++s)C[s]=b[s]-A[s]-B[s];
        const N weight=multi(A)*multi(B)*multi(C);
        std::array<int,3> H{},J{};
        for(int s=0;s<3;++s){H[s]=A[s]+B[(s+1)%3]+C[(s+2)%3];J[s]=A[s]+B[(s+2)%3]+C[(s+1)%3];}
        int ii=firstBand(H,k),jj=firstBand(J,k);
        for(int i=2;i<ii;++i)small[i]+=weight;
        if(ii<=2&&jj<=3)pair+=weight;
        size+=weight;
      }
    }
    assert(size==multi(b));
    for(int i=2;i<=2*k;++i)worst[i]=std::max(worst[i],small[i]);
    if(pair<pairmin){pairmin=pair;pairminprofile=P;}
  }
  N tailsum=0;
  for(int i=2;i<=2*k;++i){std::cout<<"i "<<i<<" max "<<3*worst[i]<<'\n';if(i>=4)tailsum+=3*worst[i];}
  std::cout<<"all "<<3*multi(b)<<" negative pair "<<3*pairmin<<" at ";
  for(auto p:pairminprofile)std::cout<<p<<' ';
  std::cout<<"tail "<<tailsum<<" difference "<<3*pairmin-tailsum<<'\n';
}
