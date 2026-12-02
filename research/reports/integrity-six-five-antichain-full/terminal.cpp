#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint32_t;
using W = uint64_t;
constexpr U universe = ~U(1);
constexpr U bit(int j){ return U(1) << j; }
int sz(U m){ return __builtin_popcount(m); }
int pop(U& m){ assert(m);int j=__builtin_ctz(m);m&=m-1;return j;}
struct Need{U one=0,two=0;bool automatic=false;};
Need need[32][32];
array<array<int,32>,120> per{};
void init(){
 array<int,5> a{0,1,2,3,4};int p=0;
 do{for(int x=1;x<32;x++)for(int j=0;j<5;j++)if(x>>j&1)per[p][x]|=1<<a[j];p++;}while(next_permutation(a.begin(),a.end()));
 assert(p==120);
 for(int i=1;i<32;i++)for(int j=i+1;j<32;j++){
   Need& z=need[i][j];z.automatic=max(sz(i&~j),sz(j&~i))>1;
   for(int k=1;k<32;k++){
     if((k&(i&~j))&&!(k&j))z.one|=bit(k);
     if((k&(j&~i))&&!(k&i))z.two|=bit(k);
   }
 }
}
bool valid(int i,int j,U b){if(i>j)swap(i,j);const auto &z=need[i][j];return z.automatic||sz(z.one&b)>=2||sz(z.two&b)>=2;}
int k;W cap;std::array<W,32> rows{};W reps=0,total=0,calls=0;
std::unordered_set<U> seen;
array<U,32> global{};
bool output=false; W lo=0,hi=UINT64_MAX;
void other(U a, const vector<Need>& needs, U future,U b,int used,const array<U,32>& g){
 calls++;
 if(used+sz(future)<k)return;
 for(auto &q:needs)if(sz(q.one&(future|b))<2&&sz(q.two&(future|b))<2)return;
 if(used>=k){
   bool ok=true;
   for(auto &q:needs)if(sz(q.one&b)<2&&sz(q.two&b)<2){ok=false;break;}
   if(ok){rows[used]++;total++;if(output&&total<=cap)cout<<a<<" "<<b<<"\n";}
 }
 while(future){
   int j=pop(future);
   other(a,needs,future&g[j],b|bit(j),used+1,g);
   if(used+sz(future)<k)return;
 }
}
void selected(U a){
 if(!seen.insert(a).second)return;
 const W r=reps++;
 for(auto &p:per){
   U m=a, t=0;
   while(m)t|=bit(p[pop(m)]);
   seen.insert(t);
 }
 if(r<lo||r>=hi)return;
 array<U,32> g{};
 for(int i=1;i<32;i++)for(int j=i+1;j<32;j++)if(valid(i,j,a))g[i]|=bit(j);
 vector<Need> needs;
 for(U p=a;p;){int i=pop(p);for(U q=p;q;){int j=pop(q);if(!need[i][j].automatic)needs.push_back(need[i][j]);}}
 other(a,needs,universe,0,0,g);
}
void recurse(U a,U future,int depth){
 if(depth==k){selected(a);return;}
 while(depth+sz(future)>=k){int j=pop(future);recurse(a|bit(j),future&global[j],depth+1);}
}
std::array<W,32> globSizes{};
void count_g(U future,int d){
 globSizes[d]++;
 while(future){int j=pop(future);count_g(future&global[j],d+1);}
}
int main(int argc,char**argv){
 if(argc<2)return 2;
 init();
 for(int i=1;i<32;i++)for(int j=i+1;j<32;j++)if(valid(i,j,universe))global[i]|=bit(j);
 k=stoi(argv[1]);assert(0<=k&&k<=31);cap=argc>2?stoull(argv[2]):0;output=cap>0;if(argc>3)lo=stoull(argv[3]);if(argc>4)hi=stoull(argv[4]);assert(lo<hi);
 if(!k&&!output){
  count_g(universe,0);
  for(int z=0;z<=31;z++)if(globSizes[z])cout<<z<<":"<<globSizes[z]<<" ";
  cout<<"\n";return 0;
 }
 recurse(0,universe,0);
 cerr<<"k "<<k<<" reps "<<reps<<" range "<<lo<<" "<<hi<<" calls "<<calls<<" rows "<<total<<" byOpp";
 for(int z=0;z<=31;z++)if(rows[z])cerr<<" "<<z<<":"<<rows[z];
 cerr<<"\n";
}
