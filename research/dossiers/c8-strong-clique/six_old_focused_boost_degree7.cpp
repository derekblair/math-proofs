#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int first(unsigned x){return __builtin_ctz(x);}
long long count(int n,int Delta,int cap,int slackPlus,int only=-1,bool emitAll=false) {
 const int b0=cap + 20 + slackPlus - (7-n)*Delta;
 if(b0<0){cout<<n<<' '<<Delta<<' '<<slackPlus<<" 0 0\n";return 0;}
 int B[7][7]{},dE=0;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)B[x][y]=B[y][x]=1<<dE++;
 vector<array<int,3>> W;
 vector<vector<unsigned>> bank(n+1);
 vector<int> p(n);iota(p.begin(),p.end(),0);
 do{for(int r=4;r<=n;r++){
  if(!is_sorted(p.begin()+r,p.end())||p[0]!=*min_element(p.begin(),p.begin()+r)||p[1]>=p[r-1])continue;
  unsigned mask=0;for(int j=0;j<r;j++)mask|=B[p[j]][p[(j+1)%r]];
  bank[r].push_back(mask);
 }}while(next_permutation(p.begin(),p.end()));
 long long tested=0,bad=0,smallBad=0;
 for(unsigned M=0;M<(1u<<dE);M++){
  if(only>=0 && bc(M)!=only)continue;
  int budget=b0-bc(M);if(budget<0)continue;
 if(n==6&&M!=0&&M!=1&&M!=3&&M!=35&&M!=39&&M!=103&&M!=615&&M!=623&&M!=751&&M!=1775&&M!=5871&&M!=5887&&M!=6143&&M!=8191)continue;
  array<int,7>d{},t{};
  array<unsigned,7>N{};
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
   if(M&B[x][y])d[x]++;
   else N[x]|=1u<<y;
  }
  W.clear();
  for(unsigned A=0;A<(1u<<n);A++)if(bc(A)==4){
   int best=100,req=4;
   for(int x=0;x<n;x++)if(A>>x&1)for(int y=x+1;y<n;y++)if(A>>y&1)
    if((((1u<<n)-1)&~A)&~(N[x]|N[y]))req=3;
   vector<pair<int,int>> E;
   for(int x=0;x<n;x++)if(A>>x&1)for(int y=x+1;y<n;y++)if((A&N[x])>>y&1)E.push_back({x,y});
   for(size_t i=0;i<E.size();i++)for(size_t j=i+1;j<E.size();j++)for(size_t k=j+1;k<E.size();k++){
    array<unsigned,7>T{};
    for(auto q:{i,j,k}){auto[x,y]=E[q];T[x]|=1<<y;T[y]|=1<<x;}
    for(unsigned roots=A;roots;roots&=roots-1){
     int root=first(roots),cost=d[root];unsigned O=1u<<root,front=O;
     while(front){int x=first(front);front&=front-1;
      unsigned z=T[x]&~O;O|=z;front|=z;
      for(;z;z&=z-1)cost+=max(0,d[first(z)]-d[x]);
     }
     if(O==A)best=min(cost,best);
    }
   }
   if(best<100)W.push_back({int(A),best,req});
  }
  array<vector<unsigned>,5> QP;
  for(int r=4;r<=n;r++){
   for(unsigned q:bank[r])if(bc(q&~M)<=8-r)QP[8-r].push_back(q);
   auto& Z=QP[8-r];sort(Z.begin(),Z.end());Z.erase(unique(Z.begin(),Z.end()),Z.end());
  }
  function<void(int,int)> go=[&](int u,int left){
   if(u<n-1){for(int i=0;i<=left;i++){t[u]=d[u]+i;go(u+1,left-i);}return;}
   t[u]=d[u]+left;tested++;
   for(auto [A,cost,need]:W){
    for(;A;A&=A-1){int x=first(A);cost+=t[x]-d[x];}
    if(cost<=Delta-6-need)return;
   }
   int L[7],U[7],D[7][7]{},A[7][7]{};
   auto link=[&](int i,int j){return i!=j && !(M&B[i][j]);};
   for(int i=0;i<n;i++){L[i]=Delta-t[i];U[i]=Delta-d[i];}
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(link(i,j)){
    D[i][j]=D[j][i]=max(0,min(L[i],L[j])-2);
    A[i][j]=A[j][i]=max(0,min(L[i]-(t[j]-d[j]),L[j]-(t[i]-d[i]))-2);
   }
   for(int b=0;b<n;b++)for(int i=0;i<n;i++)if(i!=b)for(int j=i+1;j<n;j++)if(j!=b)
    A[i][j]=A[j][i]=max(A[i][j],A[i][b]+A[j][b]-U[b]);
   for(int step=0;step<2;step++){
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(link(i,j))
     for(int b=0;b<n;b++)if(b!=i&&b!=j){
      D[i][j]=D[j][i]=max({D[i][j],1+min({L[i]-2,L[j]-4,A[j][b]-2}),1+min({L[j]-2,L[i]-4,A[i][b]-2})});
      for(int c=0;c<n;c++)if(c!=i&&c!=j&&c!=b){
       if(D[j][c]>=4&&D[b][c]>=4)D[i][j]=D[j][i]=max(D[i][j],1+min({L[i]-1,L[j]-2,A[j][b]-1}));
       if(D[i][c]>=4&&D[b][c]>=4)D[i][j]=D[j][i]=max(D[i][j],1+min({L[j]-1,L[i]-2,A[i][b]-1}));
      }
     }
    for(int b=0;b<n;b++)for(int i=0;i<n;i++)if(i!=b)for(int j=i+1;j<n;j++)if(j!=b)
     D[i][j]=D[j][i]=max(D[i][j],D[i][b]+D[j][b]-U[b]);
   }
   array<unsigned,5> good{};
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
    for(int k=1;k<=min(4,D[i][j]);k++)good[k]|=B[i][j];
   for(int s=1;s<=4;s++)for(auto q:QP[s]){
    unsigned pat=q&~M,opt=q&M;
    if(pat&~good[1])continue;
    int need=s-bc(pat);
    for(int k=4;k>0&&need;k--)for(unsigned z=opt&good[k];z&&need;z&=z-1){
     unsigned bit=z&-z;pat|=bit;opt&=~bit;need--;
    }
    if(need)continue;
    bool ok=true;for(int k=1;k<=s;k++)if(bc(pat&good[k])<s+1-k){ok=false;break;}
    if(ok)return;
   }
   if(emitAll || bad<15){cout<<"W "<<n<<' '<<Delta<<' '<<cap<<' '<<M;for(int x=0;x<n;x++)cout<<' '<<t[x];cout<<'\n';}
   bad++;
  };
  go(0,budget);
 }
 cout<<n<<' '<<Delta<<' '<<slackPlus<<' '<<tested<<' '<<bad<<'\n';

 return bad;
}
int main(int argc,char**argv){
 const int n=atoi(argv[1]), D=atoi(argv[2]), C=atoi(argv[3]);
 count(n,D,C,0,argc>4?atoi(argv[4]):-1,argc>5 && string(argv[5])=="all");
}
