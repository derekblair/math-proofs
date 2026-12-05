#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <functional>
#include <numeric>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int main(){
 for(int n:{7}){
  int B[7][7]{},p=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)B[i][j]=B[j][i]=1<<p++;
  vector<int> P(n);iota(P.begin(),P.end(),0);
  array<vector<pair<unsigned,unsigned>>,8> paths;
  do{for(int len:{5,6,7})if(len<=n){
   if(!is_sorted(P.begin()+len,P.end())||P[0]>=P[len-1])continue;
   unsigned K=0;for(int j=0;j<len-1;j++)K|=B[P[j]][P[j+1]];
   paths[len].push_back({K,B[P.front()][P[len-1]]});
  }}while(next_permutation(P.begin(),P.end()));
  array<long,22> total{},bad{},badBoth{},maxN{},maxM{},minM{};
  minM.fill(100);
  for(unsigned F=0;F<(1u<<p);F++){
   int t=p-bc(F);if(t<11||t>12)continue;
   unsigned H=(1u<<p)-1-F, end5=0,end6=0,end7=0;
   array<unsigned,7> AD{};
   for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(H&B[x][y])AD[x]|=1<<y;
   const unsigned whole=(1u<<n)-1;
   int conn=1;
   while(true){int old=conn;for(int x=0;x<n;x++)if(conn>>x&1)conn|=AD[x];if(conn==old)break;}
   if(unsigned(conn)!=whole)continue;
   array<int,128> match{};match.fill(-1);match[0]=1;
   function<int(unsigned)> pm=[&](unsigned M){
    if(match[M]>=0)return match[M];
    int x=__builtin_ctz(M);unsigned T=M&~(1u<<x);
    for(unsigned Z=T&AD[x];Z;Z&=Z-1)if(pm(T&~(Z&-Z)))return match[M]=1;
    return match[M]=0;
   };
   bool fc=true;for(int x=0;x<n;x++)if(!pm(whole&~(1u<<x)))fc=false;
   if(!fc)continue;
   for(auto [K,d]:paths[7])if(!(K&F))end7|=d;
   for(auto [K,d]:paths[5])if(!(K&F))end5|=d;
   for(auto [K,d]:paths[6])if(!(K&F))end6|=d;
   vector<unsigned>A;array<unsigned,128> R{};
   const unsigned all=(1u<<n)-1;
   for(unsigned mask=0;mask<=all;mask++){
    unsigned Q=0;for(int i=0;i<n;i++)if(mask>>i&1)for(int j=i+1;j<n;j++)if(mask>>j&1)Q|=B[i][j];
    R[mask]=Q;
    if(!(Q&end7)){A.push_back(mask);maxN[t]=max(maxN[t],long(bc(mask)));}
   }
   vector<pair<unsigned,vector<unsigned>>> viable;
   auto cross=[&](unsigned a,unsigned b,unsigned end){
    for(int x=0;x<n;x++)if(a>>x&1)for(int y=0;y<n;y++)
     if((b>>y&1)&&(B[x][y]&end))return false;
    return true;
   };
   for(auto a:A){
    vector<unsigned> pool;
    for(auto b:A)if(!(R[all^(a|b)]&H) && cross(a,b,end6))pool.push_back(b);
    int need=20-t-bc(a);
    function<bool(size_t,vector<unsigned>&)> go=[&](size_t f,vector<unsigned>&cur){
     if(int(cur.size())>=need)return true;
     for(size_t j=f;j<pool.size();j++){
      if(!all_of(cur.begin(),cur.end(),[&](auto q){return cross(q,pool[j],end5);}))continue;
      cur.push_back(pool[j]);
      if(go(j,cur))return true;
      cur.pop_back();
     }
     return false;
    };
    vector<unsigned> K;
    if(go(0,K))viable.push_back({a,pool});
   }
   if(!viable.empty()){
    assert(viable.size()==2);
    const auto& [w,L]=viable[0];
    const auto& [v,P]=viable[1];
    assert(bc(w)==3 && (v&w)==w && bc(v^w)==1);
    assert((L==vector<unsigned>{v^w}));
    bad[t]++;
   }
   total[t]++;
  }
  assert(total[11]==195615 && total[12]==218925 && bad[11]==5040 && bad[12]==840);
  for(int t=11;t<=12;t++)cout<<n<<' '<<t<<' '<<total[t]<<' '<<bad[t]<<'\n';
 }
}
