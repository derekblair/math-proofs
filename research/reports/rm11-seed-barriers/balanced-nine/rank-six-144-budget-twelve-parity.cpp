#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct L {unsigned c;array<int,4> E;bool operator<(const L&b)const{return pair{c,E}<pair{b.c,b.E};}};
int main(){
 U Q=0;for(int x=0;x<64;x++)if(!(((x&3)==3)^((x&12)==12)^((x&48)==48)))Q|=1ull<<x;
 U S=~Q;assert(popcount(Q)==36);
 vector<int>M{0};for(int i=0;i<6;i++)M.push_back(1<<i);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)M.push_back((1<<i)|(1<<j));
 array<U,22>G{};for(int i=0;i<22;i++)for(int x=0;x<64;x++)if((x&M[i])==M[i])G[i]|=1ull<<x;
 array<U,64> B{};
 for(U v:G){for(U t; (t=v&Q);){int i=bit_width(t)-1;if(!B[i]){B[i]=v;break;}v^=B[i];}}
 auto lift=[&](U w){
   U p=0;for(int i=63;i>=0;i--)if((w>>i&1)&&B[i]){w^=B[i]&Q;p^=B[i];}return pair{w,p};
 };
 array<U,64> synd{},lifts{};
 for(int i=0;i<64;i++)if(Q>>i&1)tie(synd[i],lifts[i])=lift(1ull<<i);
 vector<U> A(2);unordered_map<U,vector<pair<U,U>>> errors;
 for(U T=Q;T;T&=T-1){
  const int i=countr_zero(T);errors[synd[i]].push_back({1ull<<i,lifts[i]});
  for(U V=T&(T-1);V;V&=V-1){
   int j=countr_zero(V);errors[synd[i]^synd[j]].push_back({(1ull<<i)|(1ull<<j),lifts[i]^lifts[j]});
  }
 }
 errors[0].push_back({0,0});
 map<U,U> K;vector<pair<U,U>> W4;
 U P=0;for(unsigned i=0;i<(1u<<22);i++){
  if(i)P^=G[countr_zero(i)];U R=P&S;
  if(popcount(R)<=6)K.emplace(R,P);
 }
 assert(K.size()==6364);
 for(auto [k,p]:K)if(popcount(k)==4)W4.push_back({k,p});
 array<array<vector<L>,16>,2> table;
 for(unsigned active=0;active<2;active++){
  array<set<L>,16> S0;
  vector<int> X=active?vector<int>{-3,-1,1,3}:vector<int>{-2,0,2};
  for(int a:X)for(int b:X)for(int c:X)for(int d:X){
   const array<int,4> x{a,b,c,d};
   int cost=0;for(int v:x)cost+=active?(abs(v)==1?2:0):(v==0?1:0);
   array<int,4>e{};unsigned m=0;bool good=true;
   for(int row=0;row<4;row++){
    int Y=0;for(int j=0;j<4;j++)Y+=(popcount(unsigned(j&row))%2?-1:1)*x[j];
    if(Y%4){good=false;break;}
    m|=unsigned(abs(Y)/4%2)<<row;e[row]=Y*Y/16;
   }
   if(good)S0[m].insert({unsigned(cost),e});
  }
  for(int i=0;i<16;i++)table[active][i]=vector<L>(S0[i].begin(),S0[i].end());
 }
 set<array<U,4>> PASS;array<U,4> counts{}, survives{};array<set<int>,4> rootWeights;
 auto test=[&](U d1,U d2,U d3,int se){
   d3=(d1^d2^d3)==Q?d3:d3^Q;
   assert((d1^d2^d3)==Q);
   const int k=se==0?4:6-se;
   assert(k==0||k==2||k==4);
   const int cat=se==0?0:se==4?1:2;
   auto [sy,P0]=lift(d1&d2&d3&Q);
   vector<U> Ps;
   if(k<=2){
    auto it=errors.find(sy);if(it==errors.end())return;
    for(auto [E,p]:it->second)if(popcount(E)<=k)Ps.push_back(P0^p);
   }else{
    // Join two disjoint errors with up to two sites each.
    for(const auto &[s,L]:errors){
     auto it=errors.find(s^sy);if(it==errors.end())continue;
     for(auto [e,p]:L)for(auto [f,q]:it->second)
      if(!(e&f))Ps.push_back(P0^p^q);
    }
    sort(Ps.begin(),Ps.end());Ps.erase(unique(Ps.begin(),Ps.end()),Ps.end());
   }
   for(U p:Ps)for(U p2:{p,p^S}){
    counts[cat]++;
    array<U,4> P{p2,p2^d1,p2^d2,p2^d3};
    int J=0, lo=0;
    array<array<unsigned,16>,2> hist{};
    for(int a=0;a<64;a++){
     unsigned b=0;for(int i=0;i<4;i++)b|=(P[i]>>a&1)<<i;
     const int q=Q>>a&1;
     hist[q][b]++;
     if(!q&&b&&b!=15)J+=2;
    }
    assert(J==2*se);
    for(int q=0;q<2;q++)for(int b=0;b<16;b++)if(hist[q][b]){
      auto& V=table[q][b];assert(!V.empty());lo+=V[0].c*hist[q][b];
    }
    if(lo>12)continue;
    if(se==0)assert(lo+4<=12);
    bool ok=true;
    for(int r=0;r<4&&ok;r++){
     array<int,13> dp;dp.fill(10000);dp[0]=0;
     for(int q=0;q<2;q++)for(int b=0;b<16;b++)for(unsigned j=0;j<hist[q][b];j++){
      array<int,13> X;X.fill(10000);
      for(const auto& v:table[q][b])for(unsigned c=0;c+v.c<=12;c++)X[c+v.c]=min(X[c+v.c],dp[c]+v.E[r]);
      dp=X;
     }
     ok=dp[12]<=(r?256:112);
    }
    if(!ok)continue;
    survives[cat]++;
    sort(P.begin()+1,P.end());PASS.insert(P);
    array<array<U,7>,13> dp{};dp[0][0]=1;
    for(int q=0;q<2;q++)for(int b=0;b<16;b++)for(unsigned j=0;j<hist[q][b];j++){
     array<array<U,7>,13> X{};
     for(const auto &v:table[q][b])for(unsigned c=0;c+v.c<=12;c++)for(int i=0;i<7;i++){
      unsigned step=v.E[0];
      X[c+v.c][i]|=dp[c][i]<<step;if(i&&step)X[c+v.c][i]|=dp[c][i-1]>>(64-step);
     }
     dp=X;
    }
    for(int z=0;z<=28;z+=2)if(dp[12][z/16]>>(4*z%64)&1)rootWeights[cat].insert(z);
   }
 };
 for(bool a:{false,true})for(bool b:{false,true})test(a?Q:0,b?Q:0,0,0);
 for(auto [m,d]:K)if(m)for(bool a:{false,true})for(bool b:{false,true})
   test(a?Q:0,d^(b?Q:0),d,popcount(m));
 for(int i=0;i<(int)W4.size();i++)for(int j=i+1;j<(int)W4.size();j++){
  U a=W4[i].first,b=W4[j].first,c=a^b;
  if(popcount(c)!=4||c<b||!K.count(c))continue;
  for(bool u:{false,true})for(bool v:{false,true})test(W4[i].second^(u?Q:0),W4[j].second^(v?Q:0),K.at(c),6);
 }
 const auto Original=PASS;
 auto q0=[](unsigned x){return ((x&3)==3)^((x&12)==12)^((x&48)==48);};
 array<array<int,64>,63> gen{};
 for(unsigned v=1;v<64;v++){
  unsigned M=((v&21)<<1)|((v&42)>>1);
  for(unsigned x=0;x<64;x++){
   unsigned y=x^((popcount(x&M)%2==q0(v))?v:0);
   assert(q0(x)==q0(y));gen[v-1][x]=y;
  }
 }
 int reps=0;
 while(!PASS.empty()){
  auto p=*PASS.begin();PASS.erase(p);vector<array<U,4>> todo{p};
  for(size_t i=0;i<todo.size();i++)for(auto& g:gen){
   array<U,4> k{};
   for(int j=0;j<4;j++)for(U U0=todo[i][j];U0;U0&=U0-1)k[j]|=1ull<<g[countr_zero(U0)];
   sort(k.begin()+1,k.end());assert(Original.count(k));
   if(PASS.erase(k))todo.push_back(k);
  }
  cout<<"orbit "<<++reps<<" "<<todo.size()<<" rep";for(U U0:p)cout<<" "<<U0;cout<<endl;
 }
 for(int j=0;j<3;j++){
  cout<<j<<" candidates "<<counts[j]<<" survive per-row tests "<<survives[j]<<" root weights";
  for(int z:rootWeights[j])cout<<' '<<z;
  cout<<endl;
 }
}
