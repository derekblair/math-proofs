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
 const int delta=argc>1?atoi(argv[1]):12;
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
 for(unsigned F=1;F<(1u<<21);F++)if(!seen[F]){
  int m=bc(F);graphs[m]++;
  for(auto &p:transfer){unsigned s=0;for(unsigned z=F;z;z&=z-1)s|=p[first(z)];seen[s]=1;}
  array<vector<unsigned>,5> Q{};
  for(int r:{7,6,5,4}){
   for(unsigned C:bank[r])if(bc(C&F)==8-r)Q[8-r].push_back(C&F);
   sort(Q[8-r].begin(),Q[8-r].end());
   Q[8-r].erase(unique(Q[8-r].begin(),Q[8-r].end()),Q[8-r].end());
  }
  array<int,7>a{},e{};for(unsigned z=F;z;z&=z-1){auto [i,j]=E[first(z)];a[i]++;a[j]++;}
  function<void(int,int)> go=[&](int u,int left){
   if(u==6){
    e[u]=left;tested[m]++;
    array<unsigned,5> good{};
    for(unsigned z=F;z;z&=z-1){auto[i,j]=E[first(z)];int W=min(delta-8+a[i]-e[i],delta-8+a[j]-e[j]);for(int d=1;d<=min(4,W);d++)good[d]|=z&-z;}
    for(int s=1;s<=4;s++)for(unsigned pat:Q[s]){
     bool ok=true;for(int i=1;i<=s;i++)if(bc(pat&good[i])<s+1-i){ok=false;break;}
     if(ok)return;
    }
    if(!badG[m]||bad[m]<12){cout<<"W "<<m<<' '<<F<<' ';for(int x:e)cout<<x<<',';cout<<'\n';}
    if(delta==10||eq)weak.push_back({F,e});
    bad[m]++;return;
   }
   for(int i=0;i<=left;i++){e[u]=i;go(u+1,left-i);}
  };
  auto prev=bad[m];go(0,m-1+int(eq));if(bad[m]!=prev)badG[m]++;
 }
 for(int m=1;m<=21;m++)cout<<m<<' '<<graphs[m]<<' '<<tested[m]<<' '<<badG[m]<<' '<<bad[m]<<'\n';
 if(delta==10 && !eq){
  vector<pair<unsigned,array<int,7>>> expected{
    {16382,{6,6,0,0,0,0,0}},
    {32703,{0,6,6,0,0,0,1}},{32703,{0,6,6,0,0,1,0}},
    {32703,{0,6,6,0,1,0,0}},{32703,{0,6,6,1,0,0,0}},
    {32703,{0,6,7,0,0,0,0}},{32703,{0,7,6,0,0,0,0}},
    {32703,{1,6,6,0,0,0,0}},
    {32767,{0,7,7,0,0,0,0}},{32767,{7,0,7,0,0,0,0}},
    {32767,{7,7,0,0,0,0,0}},
    {40958,{6,6,0,0,0,0,0}},{259967,{0,0,0,0,5,5,5}}
  };
  sort(weak.begin(),weak.end());sort(expected.begin(),expected.end());
  assert(weak==expected && accumulate(tested.begin(),tested.end(),0LL)==12411811);
 }
 if(eq){
  assert(delta==11);
  const vector<pair<unsigned,array<int,7>>> want{{32703,{0,7,7,0,0,0,0}}};
  assert(weak==want && accumulate(tested.begin(),tested.end(),0LL)==18063162);
 }
 if(!eq && (delta==11||delta==12)){assert(accumulate(graphs.begin(),graphs.end(),0LL)==1043);assert(accumulate(tested.begin(),tested.end(),0LL)==12411811);assert(accumulate(bad.begin(),bad.end(),0LL)==0);}
 cout<<"totals "<<accumulate(graphs.begin(),graphs.end(),0LL)<<' '<<accumulate(tested.begin(),tested.end(),0LL)<<' '<<accumulate(badG.begin(),badG.end(),0LL)<<' '<<accumulate(bad.begin(),bad.end(),0LL)<<'\n';
}
