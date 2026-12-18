#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr array<int,9>P{1,3,9,27,81,243,729,2187,6561};
using Role=array<int,8>;
using Edge=pair<int,int>;
using Word=uint16_t;
vector<Edge> graph;
vector<Role> aut;
array<bool,6561> rank_good{};
vector<Role> reps;
array<array<int,7>,2187> digits{};
ofstream detail;
struct Core{int rare,flags;vector<Word> words;};
vector<Core> allCore;

void init(int mode){
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)
  if(Edge{a,b}!=Edge{0,1}&&Edge{a,b}!=(mode?Edge{0,2}:Edge{2,3}))graph.emplace_back(a,b);
 assert(graph.size()==8);
 array<int,5> m{0,1,2,3,4};
 do{
  Role act{};bool ok=true;
  for(int a=0;a<8;a++){
   auto[u,v]=graph[a];Edge target=minmax(m[u],m[v]);
   int k=find(graph.begin(),graph.end(),target)-graph.begin();
   if(k==8){ok=false;break;}
   act[a]=k;
  }
  if(ok)aut.push_back(act);
 }while(next_permutation(m.begin(),m.end()));
 if(!mode)assert(aut.size()==8);
 Role x{0,1,2,3,4,5,6,7};
 do{
  if(x[6]>x[7])continue;
  bool m=true;
  for(auto&a:aut){
   Role y;
   for(int j=0;j<8;j++)y[j]=a[x[j]];
   if(y[6]>y[7])swap(y[6],y[7]);
   if(y<x){m=false;break;}
  }
  if(m)reps.push_back(x);
 }while(next_permutation(x.begin(),x.end()));
 if(!mode)assert(reps.size()==2520);
 for(int w=0;w<2187;w++){int z=w;for(int&v:digits[w])v=z%3,z/=3;}
 for(int k=0;k<6561;k++){
  int x=k,r=0;array<int,8>B{};
#ifdef AUDIT
  array<bool,256>S{};S[0]=true;
#endif
  for(auto[a,b]:graph){
   int h=x%3+1;x/=3;
   int v=((h<<(2*a))^(h<<(2*b)))&255;
#ifndef AUDIT
   while(v){int j=bit_width(unsigned(v))-1;if(B[j])v^=B[j];else{B[j]=v;r++;break;}}
#else
   auto Q=S;for(int j=0;j<256;j++)if(Q[j])S[j^v]=true;
#endif
  }
#ifdef AUDIT
  r=all_of(S.begin(),S.end(),[](bool b){return b;})?8:0;
#endif
  rank_good[k]=(r==8);
 }
}

bool rank_only=false;
Core core(int R,int F){
 Core ans{R,F,{}};
#ifndef AUDIT
 auto rec=[&](auto const&self,int i,int s,int f,int z)->void{
  if(i==6){if(f||rank_only)ans.words.push_back(z+s*P[6]);return;}
  for(int h=0;h<3;h++)if(h!=s){
   int a=3-s-h;
   for(int b=0;b<3;b++)if((a!=b)==bool(F>>i&1))
    self(self,i+1,b,f^((R>>i&1)?(a+1)^(b+1):0),z+h*P[i]);
  }
 };
 rec(rec,0,0,0,0);
#else
 // Independent two-coordinate DP: cumulative rare load and incoming hue.
 // Store a set of observed word prefixes for each boundary.
 using Masks=array<array<vector<Word>,4>,3>;
 Masks before;before[0][0].push_back(0);
 for(int i=0;i<6;i++){
  Masks after;
  for(int h=0;h<3;h++)for(int c=0;c<3;c++)if(c!=h){
   int d=3-c-h;
   for(int q=0;q<3;q++)if((d!=q)==bool(F>>i&1)){
    int k=(R>>i&1)?((d+1)^(q+1)):0;
    for(int z=0;z<4;z++)
     for(int x:before[h][z])after[q][z^k].push_back(x+c*P[i]);
   }
  }
  before=move(after);
 }
 for(int h=0;h<3;h++)for(int z=rank_only?0:1;z<4;z++)
  for(int x:before[h][z])ans.words.push_back(x+h*P[6]);
#endif
 sort(ans.words.begin(),ans.words.end());
 ans.words.erase(unique(ans.words.begin(),ans.words.end()),ans.words.end());
 return ans;
}

void prepare(){
 if(rank_only){for(int F=0;F<64;F++)allCore.push_back(core(0,F));return;}
 for(int R=0;R<64;R++)if(popcount(unsigned(R))>=3)
  for(int F=0;F<64;F++)if((F&R)==R) allCore.push_back(core(R,F));
 assert(allCore.size()==233);
}

vector<pair<int,int>> options(int stem,int t){
 vector<pair<int,int>> L;
 for(int h=0;h<3;h++)if(h!=stem){
  int u=3-stem-h;
  if(t==0)L.emplace_back(u,h);
  if(t==1){L.emplace_back(stem,h);L.emplace_back(h,h);}
  if(t==2){L.emplace_back(u,stem);L.emplace_back(u,u);}
 }
 return L;
}
uint64_t next(uint64_t&s){s^=s>>12;s^=s<<25;s^=s>>27;return s*2685821657736338717ULL;}
constexpr int N=36;
vector<array<array<Word,N>,64>> samples;
void batch(){
 samples.resize(allCore.size());
 for(size_t j=0;j<allCore.size();j++){
  auto &W=allCore[j].words;
  if(W.empty())continue;
  for(int M=0;M<64;M++){
   uint64_t seed=0x32a0ab34e6ec2b07ULL+19283*j+M;
#ifdef AUDIT
   seed=0x97b494b85ad1427fULL+77363*j+M;
#endif
   for(auto &a:samples[j][M]){
    auto w=W[next(seed)%W.size()];
    int z=w;
    for(int i=0;i<6;i++)if(M>>i&1){
     int old=digits[w][i],b=(old+1+(next(seed)&1))%3;
     z+=(b-old)*P[i];
    }
    a=z;
   }
  }
 }
}
bool exhaust(Core const&C,int M,array<bool,2187> const&table){
 for(auto w:C.words){
  auto f=[&](auto const&self,int z,unsigned mask)->bool{
   if(!mask)return table[z];
   int i=countr_zero(mask);mask&=mask-1;
   int a=digits[w][i];
   for(int b=0;b<3;b++)if(a!=b)
    if(self(self,z+(b-a)*P[i],mask))return true;
   return false;
  };
  if(f(f,w,M))return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);int state=atoi(argv[1]);
 rank_only=(state&2);int mode=state&1;
 if(argc==3)detail.open(argv[2]);
 init(mode);prepare();batch();
 cout<<"mode "<<mode<<" role orders "<<reps.size()<<" rare-flag contexts "<<allCore.size()
     <<" rank-good words "<<count(rank_good.begin(),rank_good.end(),1)<<endl;
 int empty=0;uint64_t sum=0;
 for(auto&C:allCore){
  if(C.words.empty())empty++;
  sum+=C.words.size();
  if(detail.is_open()){
   detail<<C.rare<<' '<<C.flags<<' ';
   for(auto w:C.words)detail<<w<<' ';
   detail<<'\n';
  }
 }
 if(detail.is_open()){
  for(auto const&r:reps){for(int v:r)detail<<v<<' ';detail<<'\n';}
  for(int z=0;z<6561;z++)if(rank_good[z])detail<<z<<' ';
  detail<<'\n';
 }
 cout<<"total cohort words "<<sum<<" empty contexts "<<empty<<endl;
 uint64_t checked=0,back=0,fail=0;
 for(auto const&r:reps)for(int t=0;t<3;t++){
  array<bool,2187>T{};
  for(int w=0;w<2187;w++){
   auto &H=digits[w];int z=0;
   for(int i=0;i<6;i++)z+=H[i]*P[r[i]];
   for(auto[x,y]:options(H[6],t))if(rank_good[z+x*P[r[6]]+y*P[r[7]]]){T[w]=true;break;}
  }
  for(size_t j=0;j<allCore.size();j++)for(int f=0;f<64;f++){
   checked++;
   bool ok=false;
   if(!allCore[j].words.empty())
    for(int h:samples[j][f])if(T[h]){ok=true;break;}
   if(!ok){
    back++;
    if(!exhaust(allCore[j],f,T)){
     fail++;
     cout<<"FAIL "<<allCore[j].rare<<" "<<allCore[j].flags<<" "<<f<<" "<<t;
     for(int x:r)cout<<" "<<x;
     cout<<endl;
    }
   }
  }
 }
 cout<<"checked "<<checked<<" exact fallback "<<back<<" unresolved "<<fail<<endl;
}
