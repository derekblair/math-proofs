#include <iostream>
#include <algorithm>
#include <cmath>
using namespace std;
int main(){
 long L=0; for(int n=13;n<100;n++){int R=n+2,r=R+1,D=n+1;
 for(int b=3;b<=n-3;b++)for(int nested:{0,1}){
  if(nested&&b==n-3)continue;
  int need=2*R-8-2*(n-2)/3-(nested?b:1), Bout=n-2-b-nested;
  auto mmin=[](int u){int m=0;while(1+m+(m*(m-1))/2<u)++m;return m;};
  for(int u=1;u<=R;u++)for(int v=1;v<=u;v++){
   int p=u*v;
   if((b-2)*p<R*need||mmin(u)+mmin(v)>n-b-2)continue;
   int W=2*R*R+Bout*R-2*p;
   if(W<0)continue;
   int g=(2*u>r)+(3*u>2*r)+(2*v>r)+(3*v>2*r);
   if(3*(u+v)>4*r)g=max(g,3);
   for(int d=0;d<=n-b-1;d++){
    if(u==r-1 && u>1 && D-d+v>r)continue;
    if((b-1)*(D+2*R-d-u-v)>(nested?b*(R+2)+2:b*(R+1)+3))continue;
    int av=max(d-1,0);if(R*(av*av+(D-d)*g)>W)continue;
    if(L++<100)cout<<n<<" "<<b<<" "<<d<<" "<<u<<" "<<v<<" "<<g<<" "<<W/R<<"\n";
   }
  }
 }
 } cout<<"ONE_LARGE_REALIZED_EXACT residual "<<L<<"\n";return L!=0;
}
