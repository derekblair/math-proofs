#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using P=pair<U,U>;
struct G {string N;int n;vector<pair<int,int>> E;};
vector<G> gs={{"P3",3,{{0,1},{1,2}}},{"EI",3,{{0,1}}},{"EE",4,{{0,1},{2,3}}},{"P4",4,{{0,1},{1,2},{2,3}}}};
struct Rep { array<int,6>A; int label; };
map<P,Rep> rep[4], rrep[4];
vector<array<int,6>> perms;
map<P,size_t> rper[4];
U dis[64]; vector<P> orig[4], orbit[4]; vector<array<uint8_t,64>> maps;
void gen(int k){
 auto [N,n,E]=gs[k]; vector<int>d(n),ok;
 for(auto [u,v]:E)d[u]++,d[v]++;
 for(int m=1;m<(1<<n);m++){
  bool yes=1;for(auto [u,v]:E) if((m>>u&1)&&(m>>v&1))yes=0;
  if(yes)ok.push_back(m);
 }
 array<int,6>A;set<P>S,O;long count=0,labels=0;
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
   S.emplace(good[0],good[1]);
   rep[k].try_emplace({good[0],good[1]},Rep{A,e});
  }
 };
 rec(0,0);
 for(auto p:S)for(size_t z=0;z<maps.size();z++){
  auto const& mp=maps[z];
  U a=0,b=0;
  for(U u=p.first;u;u&=u-1)a|=1ULL<<mp[__builtin_ctzll(u)];
  for(U u=p.second;u;u&=u-1)b|=1ULL<<mp[__builtin_ctzll(u)];
  if(O.emplace(a,b).second){
   Rep x=rep[k].at(p); 
   // Preserve old attachment-label order by printing old profile and permutation.
   rrep[k].emplace(P{a,b},x); rper[k].emplace(P{a,b},z);
  }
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
  maps.push_back(A);perms.push_back(p);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<4;i++)gen(i);
 for(int i=0;i<4;i++)for(int j=i;j<4;j++){
  long long count=0,bad=0;
  for(auto [c,d]:orbit[j]){c=rev(c);d=rev(d);for(auto [a,b]:orig[i]){count++;if(!(a&c)&&!(b&d)){
   if(!bad){
    const auto L=rep[i].at({a,b}); const auto P=make_pair(rev(c),rev(d));
    const auto R=rrep[j].at(P); const auto perm=perms[rper[j].at(P)];
    cout<<"witness "<<gs[i].N<<" "<<gs[j].N<<" ";
    for(int x:L.A)cout<<x<<",";cout<<" "<<L.label<<" ";
    for(int x:R.A)cout<<x<<",";cout<<" "<<R.label<<" ";
    for(int x:perm)cout<<x<<",";cout<<endl;
   }
   bad++;
  }}}
  cout<<gs[i].N<<" "<<gs[j].N<<" "<<count<<" "<<bad<<endl;
 }
}
