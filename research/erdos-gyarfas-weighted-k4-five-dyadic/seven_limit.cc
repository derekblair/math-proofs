#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using W=array<int,6>;
using G=array<int,3>;
constexpr int MOD=7;
constexpr int LEN=4*MOD;
const int sig[7][3]={{1,0,0},{0,1,0},{0,0,1},{1,-1,1},{1,0,1},{0,1,-1},{-1,1,0}};
bool dy(int n){return n>0&&!(n&(n-1));}
set<W> cycles(G g){
 array<vector<pair<int,int>>,LEN>A;
 int weights[6]={0,0,0,g[0],g[1],g[2]},j=0;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++)for(int i=0;i<MOD;i++){
  int u=a*MOD+i,v=b*MOD+(i+weights[j])%MOD;
  A[u].push_back({v,j});A[v].push_back({u,j});
 }
 set<W>L;W cnt{};
 auto go=[&](auto&&self,int r,int u,uint32_t seen,int len)->void{
  for(auto [v,k]:A[u]){
   if(v==r&&len>=3){
    cnt[k]++;L.insert(cnt);cnt[k]--;
   }else if(v/MOD>=r/MOD&&!(seen>>v&1)){
    cnt[k]++;self(self,r,v,seen|(1u<<v),len+1);cnt[k]--;
   }
  }
 };
 for(int r=0;r<LEN;r+=MOD)go(go,r,r,1u<<r,1);
 return L;
}
int main(int argc,char**argv){
 int lo=argc>1?atoi(argv[1]):6,hi=argc>2?atoi(argv[2]):54;
 int cap=argc>3?atoi(argv[3]):(1<<30);
 vector<G>gains;
 for(int a=0;a<MOD;a++)for(int b=0;b<MOD;b++)for(int c=0;c<MOD;c++)
  if((a==1)||(a==0&&b==1)||(a==0&&b==0&&c==1))gains.push_back({a,b,c});
 map<G,set<W>> saved;
 uint64_t checked=0,qual=0,negative=0;
 for(int tot=lo;tot<=hi;tot++){
  uint64_t count=0;
  for(int a=1;a<=tot-5;a++)for(int b=1;b<=tot-a-4;b++)
   for(int c=1;c<=tot-a-b-3;c++)for(int d=1;d<=tot-a-b-c-2;d++)
    for(int e=1;e<=tot-a-b-c-d-1;e++){
     int f=tot-a-b-c-d-e;
     W w={a,b,c,d,e,f};
     int values[7]={a+b+d,a+c+e,b+c+f,d+e+f,a+d+f+c,a+e+f+b,b+d+e+c};
     unsigned mask=0;int nd=0;
     for(int i=0;i<7;i++)if(dy(values[i])){mask|=1u<<i;nd++;}
     checked++;
     if(nd<5)continue;
     qual++;
     for(auto g:gains){
      bool eligible=true;
      for(int i=0;i<7;i++)if(mask>>i&1){
       int t=0;for(int j=0;j<3;j++)t+=sig[i][j]*g[j];
       if(t%MOD==0){eligible=false;break;}
      }
      if(!eligible)continue;
      auto v=saved.find(g);
      if(v==saved.end())v=saved.emplace(g,cycles(g)).first;
      bool hit=false;
      for(auto z:v->second){
       int n=0;for(int i=0;i<6;i++)n+=z[i]*w[i];
       if(dy(n)&&n<=cap){hit=true;break;}
      }
      if(!hit){
       count++;negative++;
       cout<<"negative "<<tot;
       for(int x:w)cout<<" "<<x;
       for(int x:g)cout<<" "<<x;
       cout<<"\n";
      }
     }
    }
  cerr<<"sum "<<tot<<": "<<count<<" negative normalized pairs\n";
 }
 cerr<<"checked "<<checked<<" weights; "<<qual<<" with five dyadic base circuits; "<<negative<<" obstruction pairs\n";
}
