#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int S=243;
using Side=bitset<S>;
using Tab=array<array<Side,S>,16>;
struct Model{int h,A[6][6]={};};
using V=array<int,5>;
V digits(int x){V a{};for(int &v:a){v=x%3;x/=3;}return a;}
int mask(V v){int r=0;for(int i=0;i<5;i++)if(v[i])r|=1<<i;return r;}
int main(){
 vector<Model> M;
 ifstream words("WORDS456.txt");int h,w;
 while(words>>h>>w)if(h>=5){
  Model m{h};int b=0;
  for(int i=0;i<h;i++)for(int j=i+1;j<h;j++){m.A[i][j]=w>>b++&1;m.A[j][i]=1-m.A[i][j];}
  M.push_back(m);
 }
 Tab U{};array<vector<int>,16> inputs;array<vector<pair<int,int>>,16> counts;
 ifstream holes("FORK-SUPPORT.log");string s;int f,x,y;
 while(holes>>s){
  if(s=="OPEN"){holes>>f>>x>>y;
   for(int a=0;a<S;a++)if(mask(digits(a))==x)
    for(int b=0;b<S;b++)if(mask(digits(b))==y)U[f][a].set(b);
  }else{string rest;getline(holes,rest);}
 }
 int num=0;
 for(int f=0;f<16;f++)for(int x=0;x<S;x++)if(U[f][x].any()){
  inputs[f].push_back(x);num+=U[f][x].count();
 }
 if(num!=2544)abort();
 Tab solved{};
 for(int h=5;h<=6;h++)for(int d=-3;d<=11-h;d++){
  Tab common=U;
  for(int f=0;f<16;f++)for(int a:inputs[f])common[f][a]&=~solved[f][a];
  for(const auto&m:M)if(m.h==h){
   array<vector<int>,16> active; int number=0;
   for(int ff=0;ff<16;ff++)for(int a:inputs[ff])if(common[ff][a].any()){active[ff].push_back(a);++number;}
   if(!number)break;
   Tab feasible{};int p[6]={0,1,2,3,4,5};int lc[6]={},rc[6]={};
   for(int i=0;i<h;i++){
    for(int j=0;j<i;j++)lc[i]+=2*m.A[j][i]-1;
    for(int j=i+1;j<h;j++)rc[i]+=2*m.A[i][j]-1;
   }
   unordered_map<int,Side> L,R;
   auto ok=[&](V C,int assigned,int excess,unordered_map<int,Side>&cache)->const Side&{
    int key=assigned+1;
    for(int x:C)key=6*key+x;
    if(auto z=cache.find(key);z!=cache.end())return z->second;
    Side side;
    for(int j=0;j<S;j++){
     auto X=digits(j);int B=accumulate(X.begin(),X.end(),0);
     if(excess+2*B<0)continue;
     if(assigned>=0){if(!X[assigned])continue;--X[assigned];}
     vector<pair<int,int>> jobs;
     for(int i=0;i<5;i++)if(X[i])jobs.emplace_back(C[i],X[i]);
     sort(jobs.rbegin(),jobs.rend());
     int cum=0;bool yes=true;
     for(auto [credit,n]:jobs){cum+=n;if(2*cum>2*B+excess+1-credit){yes=false;break;}}
     if(yes)side.set(j);
    }
    return cache.emplace(key,side).first->second;
   };
   do{
    f=m.A[p[0]][p[1]]+2*m.A[p[1]][p[2]]+4*m.A[p[0]][p[3]]+8*m.A[p[0]][p[4]];
    if(active[f].empty())continue;
    V a{},b{};for(int i=0;i<5;i++){a[i]=lc[p[i]];b[i]=rc[p[i]];}
    auto use=[&](int i,int j){
      auto &A=ok(a,i,d,L);auto &B=ok(b,j,8-h-d,R);
      for(int t:active[f])if(A[t])feasible[f][t]|=B&common[f][t];
    };
    use(-1,-1);
    if(h==6)for(int i=0;i<5;i++){
      if(m.A[p[5]][p[i]])use(i,-1);else use(-1,i);
    }
   }while(next_permutation(p,p+h));
   for(int f=0;f<16;f++)for(int a:inputs[f])common[f][a]&=feasible[f][a];
  }
  for(int f=0;f<16;f++)for(int a:inputs[f])solved[f][a]|=common[f][a];
 }
 int open=0;
 for(int f=0;f<16;f++)for(int a:inputs[f]){
  auto b=U[f][a]&~solved[f][a];open+=b.count();
  for(int j=0;j<S;j++)if(b[j])cout<<"OPEN "<<f<<' '<<a<<' '<<j<<'\n';
 }
 cout<<"EXACT "<<num-open<<' '<<num<<" OPEN "<<open<<'\n';
}
