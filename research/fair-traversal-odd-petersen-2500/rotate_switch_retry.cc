#include <bits/stdc++.h>
using namespace std;
vector<int> solve(int n,int k,int limit,mt19937 &rng){
 int m=2*n;
 vector<int> a(m),idx(m);
 vector<array<int,3>> g(m);
 for(int i=0;i<n;i++){
  g[i]={(i+1)%n,(i+n-1)%n,i+n};
  g[i+n]={n+(i+k)%n,n+(i+n-k)%n,i};
 }
 for(int i=0;i<n;i++)a[i]=i;
 for(int i=0;i<n;i++)a[i+n]=n+((n-1+i*k)%n);
 auto init=[&](){for(int i=0;i<m;i++)idx[a[i]]=i;};
 init();auto best=a;int cost=1,hi=1,goal=(2*n+1)/3;
 for(int step=0;step<limit;step++){
  if(cost>=goal)return a;
  if(rng()%4==0){
   int i=rng()%n;
   int j=(i+1)%n,l=(i+k)%n,q=(j+k)%n;
   array<int,8> cyc={i,j,j+n,q+n,q,l,l+n,i+n};
   array<bool,8> has;
   bool alt=true;
   for(int m0=0;m0<8;m0++)has[m0]=abs(idx[cyc[m0]]-idx[cyc[(m0+1)%8]])==1;
   for(int m0=0;m0<8;m0++)if(has[m0]!=(has[0]^(m0&1)))alt=false;
   if(!alt||(!has[0]&&rng()%16>=3+(step/10000)%6))continue;
   vector<int> newpath={a[0]};
   newpath.reserve(m);
   int last=-1;
   while(true){
    int u=newpath.back(),v=-1,t=idx[u];
    auto goodEDGE=[&](int x){
     if(x<0||x==last)return;
     bool used=abs(idx[u]-idx[x])==1;
     for(int j0=0;j0<8;j0++)
      if((cyc[j0]==u&&cyc[(j0+1)%8]==x)||(cyc[j0]==x&&cyc[(j0+1)%8]==u))used=!used;
     if(used)v=x;
    };
    for(int x:g[u])goodEDGE(x);
    if(v<0)break;
    last=u;newpath.push_back(v);
    if(newpath.size()>size_t(m))abort();
   }
   if(newpath.size()!=size_t(m))continue;
   a.swap(newpath);init();cost+=has[0]?4:-4;
   if(cost>hi){hi=cost;best=a;}
   continue;
  }
  bool right=rng()&1;
  int x=right?a[m-1]:a[0];
  int y=g[x][rng()%3],j=idx[y];
  if(right){
   if(j>=m-2)continue;
   int delta=(x%n==y%n)-(a[j+1]%n==y%n);
   if(delta<0&&rng()%16>=7+(step/10000)%7)continue;
   reverse(a.begin()+j+1,a.end());
   for(int i=j+1;i<m;i++)idx[a[i]]=i;
   cost+=delta;
  }else{
   if(j<=1)continue;
   int delta=(x%n==y%n)-(a[j-1]%n==y%n);
   if(delta<0&&rng()%16>=7+(step/10000)%7)continue;
   reverse(a.begin(),a.begin()+j);
   for(int i=0;i<j;i++)idx[a[i]]=i;
   cost+=delta;
  }
  if(cost>hi){hi=cost;best=a;}
  if(step%10000==9999&&cost<hi-9){a=best;cost=hi;init();}
 }
 return best;
}
int main(int argc,char**argv){
 int low=argc>1?atoi(argv[1]):53,high=argc>2?atoi(argv[2]):100,limit=argc>3?atoi(argv[3]):200000;
 mt19937 rng(argc>4?atoi(argv[4]):1962447);
 for(int n=low;n<=high;n++)if(n%2)for(int k=2;2*k<n;k++)if((k*k+1)%n==0 && (argc<6 || k==atoi(argv[5]))){
  vector<int> p=solve(n,k,limit,rng);
  int cnt=0;for(int i=1;i<int(p.size());i++)cnt+=p[i-1]%n==p[i]%n;
  cout<<n<<" "<<k<<" "<<cnt;
  for(int z:p)cout<<" "<<z;
  cout<<"\n"<<flush;
 }
}
