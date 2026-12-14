#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int low(unsigned x){return __builtin_ctz(x);}
int main(){
 int B[6][6]{},k=0;for(int u=0;u<6;u++)for(int v=u+1;v<6;v++) B[u][v]=B[v][u]=1<<k++;
 for(int delta:{16,17,18}){
  long long tested=0,weak=0;array<int,9> Q{};
  for(unsigned M=0;M<(1u<<15);M++){
   int base=bc(M),budget=23-delta-base;
   if(budget<0)continue;
   array<unsigned,6>N{};array<int,6>d{};
   for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
    if(M&B[i][j])d[i]++;else N[i]|=1u<<j;
   }
   vector<unsigned> W;
   for(unsigned a=0;a<64;a++)if(bc(a)==4){
    unsigned s=a&-a,r=s;
    while(r){unsigned z=N[low(r)]&a&~s;r=(r&(r-1))|z;s|=z;}
    if(s==a)W.push_back(a);
   }
   array<int,6> t=d;
   function<void(int,int)> go=[&](int u,int left){
    if(u==5){
     t[u]=d[u]+left;tested++;
     for(auto M:W){int sum=0;for(;M;M&=M-1)sum+=t[low(M)];if(sum<=delta-10)return;}
     if(delta==17){assert(base==6 && budget==0);assert(all_of(d.begin(),d.end(),[](int z){return z==2;}));}
     weak++;Q[base]++;
     return;
    }
    for(int i=0;i<=left;i++){t[u]=d[u]+i;go(u+1,left-i);}
   };
   go(0,budget);
  }
  cout<<delta<<' '<<tested<<' '<<weak;for(int x:Q)cout<<' '<<x;cout<<'\n';
 }
}
