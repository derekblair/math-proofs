#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using P=pair<U,U>; using Tagged=tuple<U,U,int,int>;
struct G {string N;int n;vector<pair<int,int>> E;};
vector<G> gs={{"P3",3,{{0,1},{1,2}}},{"EI",3,{{0,1}}},{"EE",4,{{0,1},{2,3}}},{"P4",4,{{0,1},{1,2},{2,3}}}};
U dis[64]; vector<Tagged> orig[4], orbit[4]; vector<array<uint8_t,64>> maps;
void gen(int k){
 auto [N,n,E]=gs[k]; vector<int>d(n),ok;
 for(auto [u,v]:E)d[u]++,d[v]++;
 for(int m=1;m<(1<<n);m++){
  bool yes=1;for(auto [u,v]:E) if((m>>u&1)&&(m>>v&1))yes=0;
  if(yes)ok.push_back(m);
 }
 array<int,6>A;set<Tagged>S,O;long count=0,labels=0;
 function<void(int,int)> rec=[&](int j,int low){
  if(j<6){for(int x=low;x<(int)ok.size();x++) A[j]=ok[x],rec(j+1,x);return;}
  for(int i=0;i<n;i++){int f=d[i];for(int a:A)f+=a>>i&1;if(f<2||f>(d[i]==n-1?6:3))return;}
  count++;vector<pair<int,int>>F;
  for(int j=0;j<6;j++)for(int i=0;i<n;i++)if(A[j]>>i&1)F.push_back({j,i});
  for(int e=0;e<(1<<(E.size()+F.size()));e++){
   U good[2]={};labels++;
   for(int m=0;m<(1<<n);m++){
    bool yes=1;int z=0;for(auto [u,v]:E){int c=e>>z++&1;if((m>>u&1)==c&&(m>>v&1)==c){yes=0;break;}}
    if(!yes)continue;
    int force[2]={};
    for(auto [j,i]:F){int c=e>>z++&1;if((m>>i&1)==c)force[1-c]|=1<<j;}
    if(force[0]&force[1])continue;
    for(int t=0;t<2;t++)good[t]|=dis[force[t]];
   }
   int doubles=0,both=15;for(int a:A)if(__builtin_popcount((unsigned)a)==2){doubles++;both&=a;}
   if(doubles==2)doubles+=__builtin_popcount((unsigned)both);
   S.emplace(good[0],good[1],doubles,k==2&&((e&1)==(e>>1&1)));
  }
 };
 rec(0,0);
 for(auto p:S)for(size_t z=0;z<maps.size();z++){
  auto const& mp=maps[z];
  auto [pa,pb,dd,mm]=p;U a=0,b=0;
  for(U u=pa;u;u&=u-1)a|=1ULL<<mp[__builtin_ctzll(u)];
  for(U u=pb;u;u&=u-1)b|=1ULL<<mp[__builtin_ctzll(u)];
  O.emplace(a,b,dd,mm);
 }
 orig[k].assign(S.begin(),S.end());orbit[k].assign(O.begin(),O.end());
 cout<<N<<" profiles "<<count<<" labels "<<labels<<" interfaces "<<S.size()<<" relabeled "<<O.size()<<endl;
}
U rev(U x){x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);
x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL); return __builtin_bswap64(x);}
int main(){
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(!(i&j))dis[i]|=1ULL<<j;
 array<int,6>p={0,1,2,3,4,5};do{
  array<uint8_t,64> A={};for(int m=0;m<64;m++)for(int j=0;j<6;j++)if(m>>j&1)A[m]|=1<<p[j];
  maps.push_back(A);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<4;i++)gen(i);
 for(int i=0;i<4;i++)for(int j=i;j<4;j++){
  long long count=0,bad=0;
  
  map<array<int,4>,int> fail;
  for(auto [c,d,md,mc]:orbit[j]){c=rev(c);d=rev(d);for(auto [a,b,ld,lc]:orig[i]){count++;if(!(a&c)&&!(b&d))fail[{ld,lc,md,mc}]++;}}
  cout<<gs[i].N<<" "<<gs[j].N<<" "<<count<<" types "<<fail.size()<<endl;
  for(auto [tag,num]:fail){
   const bool strong=(i==2&&tag[0]>=2)||(j==2&&tag[2]>=2);
   const bool noMono=(i!=2||!tag[1])&&(j!=2||!tag[3]);
   if(!strong||!noMono||(i==2&&j==3&&tag[0]!=3))return 1;
   cout<<"  "<<tag[0]<<" "<<tag[1]<<" "<<tag[2]<<" "<<tag[3]<<" "<<num<<endl;
  }
 }
}
