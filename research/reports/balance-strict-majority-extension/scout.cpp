#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using I=int64_t;
double signval(I L,I m,I j,I r) {
  const I T=L+m,k=r+j-1;
  const I lo=std::max(I(0),k-L),hi=std::min(m,k);
  const I mode=(m+1)*(k+1)/(T+2);
  assert(lo<=mode&&mode<=hi);
  double s=mode<j?-1:1,w=1;
  for(I i=mode;i<hi;i++){
    w*=double((k-i)*(m-i))/((i+1)*(L-k+i+1));
    if(w<1e-19)break;
    s+=i+1<j?-w:w;
  }
  w=1;
  for(I i=mode;i>lo;i--){
    w*=double(i*(L-k+i))/((k-i+1)*(m-i+1));
    if(w<1e-19)break;
    s+=i-1<j?-w:w;
  }
  return s;
}
int main(int argc,char**argv){
  const I L=argc>1?std::atoll(argv[1]):(I(1)<<25),m=2848;
  for(I j=1;j<=m;j++){
    I lo=5725,hi=L;
    while(lo+1<hi){
      I x=(lo+hi)/2;
      if(signval(L,m,j,x)<0)lo=x;else hi=x;
    }
    assert(signval(L,m,j,lo)<0&&signval(L,m,j,lo+1)>0);
    std::cout<<lo<<"\n";
  }
}
