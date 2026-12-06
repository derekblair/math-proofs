#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int first(unsigned x){return __builtin_ctz(x);}
int main(int argc,char**argv){
 const bool eq=argc>2;
 if(eq)assert(string(argv[2])=="equality");
 const int delta=7;
 int b[7][7]{},k=0;array<pair<int,int>,21> E{};
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){b[i][j]=b[j][i]=1<<k;E[k++]={i,j};}
 assert(k==21);
 array<vector<unsigned>,8> bank;
 vector<array<int,21>> transfer;
 array<int,7>P{};iota(P.begin(),P.end(),0);
 do{
  array<int,21>A{};
  for(int i=0;i<21;i++)A[i]=b[P[E[i].first]][P[E[i].second]];
  transfer.push_back(A);
  for(int r:{4,5,6,7}){
   if(!is_sorted(P.begin()+r,P.end())|| P[0]!=*min_element(P.begin(),P.begin()+r)||P[1]>=P[r-1])continue;
   unsigned q=0;for(int i=0;i<r;i++)q|=b[P[i]][P[(i+1)%r]];
   bank[r].push_back(q);
  }
 }while(next_permutation(P.begin(),P.end()));
 vector<unsigned char> seen(1<<21,0);
 vector<pair<unsigned,array<int,7>>> weak;
 array<long long,22> graphs{},bad{},tested{},badG{};
 for(unsigned F:{63,2047,32767,262143,1048575,2097151}){
  int m=bc(F);graphs[m]++;
  for(auto &p:transfer){unsigned s=0;for(unsigned z=F;z;z&=z-1)s|=p[first(z)];seen[s]=1;}
  array<vector<unsigned>,5> Q{};
  for(int r:{7,6,5,4}){
   for(unsigned C:bank[r])if(bc(C&F)<=8-r)Q[8-r].push_back(C);
   sort(Q[8-r].begin(),Q[8-r].end());
   Q[8-r].erase(unique(Q[8-r].begin(),Q[8-r].end()),Q[8-r].end());
  }
  unsigned M[7]{},P[7][7]{};
  for(int i=0;i<21;i++)if(!(F>>i&1)){auto[x,y]=E[i];M[x]|=1u<<y;M[y]|=1u<<x;}
  for(int r=0;r<7;r++){
   auto walk=[&](auto&&self,int v,unsigned R,int d)->void{
    P[d][r]|=1u<<v;
    for(unsigned X=M[v]&R;X;X&=X-1)self(self,first(X),R^(X&-X),d+1);
   };
   walk(walk,r,127^(1u<<r),0);
  }
  array<int,7>a{},e{};for(unsigned z=F;z;z&=z-1){auto [i,j]=E[first(z)];a[i]++;a[j]++;}
  int loss=0;
  function<void(int,int)> go=[&](int u,int left){
   if(u==6){
    e[u]=left;tested[m]++;
    for(int k=0;k<7;k++)if(6-a[k]+e[k]>delta)return;

    int U[7],L[7],D[7][7]{},A[7][7]{};
    for(int k=0;k<7;k++){U[k]=delta-6+a[k];L[k]=U[k]-e[k];}
    for(unsigned z=F;z;z&=z-1){
     auto[i,j]=E[first(z)];
     int q=(P[5][i]>>j&1)?0:(P[3][i]>>j&1)?1:2;
     D[i][j]=D[j][i]=max(0,min(L[i],L[j])-q);
     A[i][j]=A[j][i]=max(0,min(L[i]-e[j],L[j]-e[i])-q);
    }
    for(unsigned z=F;z;z&=z-1){
     auto [i,j]=E[first(z)];
     for(int b=0;b<7;b++)if(b!=i&&b!=j){
      D[i][j]=D[j][i]=max({D[i][j],1+min({L[i]-2,L[j]-4,A[j][b]-2}),1+min({L[j]-2,L[i]-4,A[i][b]-2})});
     }
    }
    for(int b=0;b<7;b++)for(int i=0;i<7;i++)if(i!=b)for(int j=i+1;j<7;j++)if(j!=b){
     D[i][j]=D[j][i]=max(D[i][j],D[i][b]+D[j][b]-U[b]);
    }

    for(int b=0;b<7;b++)for(int i=0;i<7;i++)if(i!=b)for(int j=i+1;j<7;j++)if(j!=b)
     A[i][j]=A[j][i]=max(A[i][j],A[i][b]+A[j][b]-U[b]);
    for(int step=0;step<2;step++){
     for(unsigned z=F;z;z&=z-1){
      auto [i,j]=E[first(z)];
      for(int b=0;b<7;b++)if(b!=i&&b!=j)
       for(int c=0;c<7;c++)if(c!=i&&c!=j&&c!=b){
        if(D[j][c]>=4&&D[b][c]>=4)D[i][j]=D[j][i]=max(D[i][j],1+min({L[i]-1,L[j]-2,A[j][b]-1}));
        if(D[i][c]>=4&&D[b][c]>=4)D[i][j]=D[j][i]=max(D[i][j],1+min({L[j]-1,L[i]-2,A[i][b]-1}));
       }
     }
     for(int b=0;b<7;b++)for(int i=0;i<7;i++)if(i!=b)for(int j=i+1;j<7;j++)if(j!=b)
      D[i][j]=D[j][i]=max(D[i][j],D[i][b]+D[j][b]-U[b]);
    }
    for(int x=0;x<7;x++)for(int y=x+1;y<7;y++)
     if((P[6][x]>>y&1)&&D[x][y]>0)return;
    array<unsigned,5> good{};
    for(int k=0;k<21;k++){auto[i,j]=E[k];for(int b=1;b<=min(4,D[i][j]);b++)good[b]|=1u<<k;}
    for(int s=1;s<=4;s++)for(unsigned cyc:Q[s]){
     unsigned pat=cyc&F, opt=cyc&~F;
     if(pat&~good[1])continue;
     int add=s-bc(pat);
     for(int q=4;q>=1 && add;q--)for(unsigned t=opt&good[q];t&&add;t&=t-1){
      unsigned b=t&-t;pat|=b;opt&=~b;add--;
     }
     if(add)continue;
     bool ok=true;for(int i=1;i<=s;i++)if(bc(pat&good[i])<s+1-i){ok=false;break;}
     if(ok)return;
    }
    if(true){cout<<"W "<<m<<' '<<F<<' '<<loss<<' ';for(int x:e)cout<<x<<',';cout<<'\n';}
    weak.push_back({F,e});
    bad[m]++;return;
   }
   for(int i=0;i<=left;i++){e[u]=i;go(u+1,left-i);}
  };
  auto prev=bad[m];for(loss=0;loss<=min(m-1,21-m);loss++)go(0,m-1-loss);if(bad[m]!=prev)badG[m]++;
 }
 for(int m=1;m<=21;m++)cout<<m<<' '<<graphs[m]<<' '<<tested[m]<<' '<<badG[m]<<' '<<bad[m]<<'\n';
 const vector<pair<unsigned,array<int,7>>> control{
  {16382,{5,5,2,0,0,0,0}},
  {16382,{6,6,0,0,0,0,0}},
  {32703,{0,6,6,0,0,0,1}},
  {32703,{0,6,6,0,0,1,0}},
  {32703,{0,6,6,0,1,0,0}},
  {32703,{0,6,6,1,0,0,0}},
  {32703,{0,6,7,0,0,0,0}},
  {32703,{0,7,6,0,0,0,0}},
  {32703,{1,6,6,0,0,0,0}},
  {32703,{2,5,5,0,0,0,1}},
  {32703,{2,5,5,0,0,1,0}},
  {32703,{2,5,5,0,1,0,0}},
  {32703,{2,5,5,1,0,0,0}},
  {32703,{2,5,6,0,0,0,0}},
  {32703,{2,6,5,0,0,0,0}},
  {32703,{3,5,5,0,0,0,0}},
  {32767,{0,7,7,0,0,0,0}},
  {32767,{2,6,6,0,0,0,0}},
  {32767,{6,2,6,0,0,0,0}},
  {32767,{6,6,2,0,0,0,0}},
  {32767,{7,0,7,0,0,0,0}},
  {32767,{7,7,0,0,0,0,0}},
 };
 cout<<"totals "<<accumulate(graphs.begin(),graphs.end(),0LL)<<' '<<accumulate(tested.begin(),tested.end(),0LL)<<' '<<accumulate(badG.begin(),badG.end(),0LL)<<' '<<accumulate(bad.begin(),bad.end(),0LL)<<'\n';
}
