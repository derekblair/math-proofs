#include <algorithm>
#include <array>
#include <climits>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
long long opt(const array<int,5>& x,int q) {
 long long best=LLONG_MAX;
 for(int z=0;z<5;z++)for(int mask=0;mask<32;mask++) {
  if(mask>>z&1)continue;
  array<int,5> y{};
  int s=0;for(int i=0;i<5;i++)if(mask>>i&1)y[i]=x[i],s+=y[i];
  if(s>q||q-s>x[z])continue;
  y[z]=q-s;
  long long ec=0;for(int i=0;i<5;i++)ec+=1LL*y[i]*y[(i+1)%5];
  best=min(best,ec);
 }
 return best;
}
int main(int argc,char**argv) {
 int n=argc==2 ? atoi(argv[1]) : 60;
 if(n<2||n>100) return 1;
 for(int w=n/2;w<=n*4/5;w+=max(1,n/40)){
  long long best=0;vector<int> v;int tested=0;
  for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++)for(int c=0;c<=n-a-b;c++)for(int d=0;d<=n-a-b-c;d++) {
   int e=n-a-b-c-d;if(a>min({b,c,d,e})||b>e)continue;
   tested++;long long r=opt({a,b,c,d,e},w);
   if(100*r>max(20LL*n*w-8LL*n*n,25LL*n*(2*w-n))) {cerr<<"bad bound"<<endl;return 2;} if(r>best)best=r,v={a,b,c,d,e};
  }
  cout<<n<<" "<<w<<" "<<best<<" "<<(w-n*.4)*n*.2<<" "<<tested<<" sizes ";for(int x:v)cout<<x<<" ";cout<<endl;
 }
}