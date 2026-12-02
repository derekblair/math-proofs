#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
#include "shape.h"
using namespace std;
int size(U b){return sz(b);}
U first=0,second=0;
struct Need{U one=0,two=0;int t1=0,t2=0;bool automatic=false;};
array<array<array<Need,32>,32>,2> need;
vector<array<int,32>> per;
array<U,32> global{};
std::unordered_set<U> seen;
array<W,11> rows{};
int midMask=0; bool emit=false,flip=false;
int k=0;W calls=0,reps=0,total=0;
bool valid(const Need &q,U b) {
 return q.automatic||size(q.one&b)+q.t1>=2||size(q.two&b)+q.t2>=2;
}
void init(const Shape& shape){
 first=flip?shape.lower:shape.upper;
 second=flip?shape.upper:shape.lower;
 auto middle=shape.chosen(midMask);
 for(auto &p:shape.automorphisms){
   bool preserve=true;
   if(!middle.empty()){
     vector<pair<U,U>> out;
     for(auto [d,u]:middle)out.emplace_back(p[d],p[u]);
     sort(out.begin(),out.end());
     preserve=out==middle;
   }
   if(preserve)per.push_back(p);
 }
 for(int side=0;side<2;side++)
  for(int i=1;i<32;i++)for(int j=i+1;j<32;j++){
   auto &q=need[side][i][j];
   q.automatic=max(size(i&~j),size(j&~i))>=2;
   for(int b=1;b<32;b++){
    if((b&i)&&!(b&j))q.one|=bit(b);
    if((b&j)&&!(b&i))q.two|=bit(b);
   }
   for(auto [d,u]:middle){
     U signature=(side==0)!=flip?u:d;
     q.t1+=bool(signature&i)&&!(signature&j);
     q.t2+=bool(signature&j)&&!(signature&i);
   }
  }
 for(int i=1;i<32;i++)for(int j=i+1;j<32;j++)
  if(valid(need[0][i][j],second))global[i]|=bit(j);
}
void candidates(U A,U B,U possible,int n,const array<U,32>& g,const vector<Need>& guards){
 ++calls;
 if(n+size(possible)<k)return;
 for(const auto &q:guards)if(!valid(q,B|possible))return;
 if(n>=k){
  bool hit=true;for(const auto&q:guards)if(!valid(q,B)){hit=false;break;}
  if(hit){++rows[n];++total;if(emit)cout<<(flip?B:A)<<" "<<(flip?A:B)<<" "<<midMask<<"\n";}
 }
 if(n==10||n+k==17)return;
 while(possible){
  int x=pop(possible);
  candidates(A,B|bit(x),possible&g[x],n+1,g,guards);
  if(n+size(possible)<k)return;
 }
}
void selected(U A){
 if(!seen.insert(A).second)return;
 ++reps;
 for(auto&p:per){U m=A,t=0;while(m)t|=bit(p[pop(m)]);seen.insert(t);}
 array<U,32> g{};
 for(int i=1;i<32;i++)for(int j=i+1;j<32;j++)
  if(valid(need[1][i][j],A))g[i]|=bit(j);
 vector<Need> guards;
 for(U p=A;p;){int i=pop(p);for(U q=p;q;){int j=pop(q);if(!need[0][i][j].automatic)guards.push_back(need[0][i][j]);}}
 candidates(A,0,second,0,g,guards);
}
void recurse(U A,U future,int n){
 if(n==k){selected(A);return;}
 while(n+size(future)>=k){int i=pop(future);recurse(A|bit(i),future&global[i],n+1);}
}
int main(int argc,char**argv){
 if(argc<5)return 2;
 Shape shape(argv[1]);k=stoi(argv[2]);assert(0<=k&&k<=8);
 midMask=stoi(argv[3]);flip=stoi(argv[4]);emit=argc>5;
 init(shape);
 recurse(0,first,0);
 cerr<<argv[1]<<" k "<<k<<" middle "<<midMask<<" flip "<<flip<<" reps "<<reps<<" calls "<<calls<<" rows "<<total<<" byOpp";
 for(int j=0;j<=10;j++)if(rows[j])cerr<<" "<<j<<":"<<rows[j];
 cerr<<"\n";
}
