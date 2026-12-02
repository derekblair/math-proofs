#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
#include <bitset>
#include "shape.h"
using namespace std;
int size(U b){return sz(b);}
U first=0,second=0;
struct Need{U one=0,two=0;int t1=0,t2=0;bool automatic=false;};
array<array<array<Need,32>,32>,2> need;
vector<array<int,32>> per;
array<U,32> global{};
int midMask=0; bool emit=false,flip=false;
using Cuts=bitset<720>;
Cuts allCuts;
Cuts allowCuts[2][32][32];
void initCuts(const Shape& shape){
 array<int,5> order{0,1,2,3,4};
 int cidx=0;
 auto mid=shape.chosen(midMask);
 do {
  array<int,5> pos{};
  for(int i=0;i<5;i++)pos[order[i]]=i;
  bool ok=true;
  for(int j=0;j<5;j++)for(U m=shape.before[j];m;)if(pos[pop(m)]>=pos[j])ok=false;
  if(!ok)continue;
  vector<pair<int,int>> ends;
  for(auto [d,u]:mid){
   int a=0,b=4;
   while(d)a=max(a,pos[pop(d)]);
   while(u)b=min(b,pos[pop(u)]);
   ends.emplace_back(a,b);
  }
  for(size_t i=0;i<mid.size();++i)for(size_t j=i+1;j<mid.size();++j)if(ends[i]==ends[j]){
   auto [d,u]=mid[i]; auto [e,v]=mid[j];
   if(max(sz(u&~v)+sz(e&~d),sz(v&~u)+sz(d&~e))<2)ok=false;
  }
  if(!ok)continue;
  int lo[32],hi[32];
  for(int m=1;m<32;m++){
   lo[m]=4;hi[m]=4;
   for(U z=m;z;){int a=pos[pop(z)];lo[m]=min(lo[m],a);hi[m]=min(hi[m],4-a);}
  }
  for(int q=0;q<=5;q++){
   allCuts.set(cidx);
   for(int s=0;s<2;s++){
    bool upper=(s==0)!=flip;
    for(int a=1;a<32;a++)for(int b=a+1;b<32;b++){
     if(max(sz(a&~b),sz(b&~a))>=2 ||
       (upper?min(5-q,hi[a])!=min(5-q,hi[b]):min(q,lo[a])!=min(q,lo[b])))
      allowCuts[s][a][b].set(cidx);
    }
   }
   ++cidx;
  }
 } while(next_permutation(order.begin(),order.end()));
}
Cuts addCut(Cuts t,int side,int sig,U selected){
 while(selected){
  int j=pop(selected);
  t&=allowCuts[side][min(sig,j)][max(sig,j)];
 }
 return t;
}

std::unordered_set<U> seen;
array<W,11> rows{};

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
void candidates(U A,U B,U possible,int n,const array<U,32>& g,const vector<Need>& guards,Cuts active){
 ++calls;
 if(active.none()||n+size(possible)<k)return;
 for(const auto &q:guards)if(!valid(q,B|possible))return;
 if(n>=k){
  bool hit=true;for(const auto&q:guards)if(!valid(q,B)){hit=false;break;}
  if(hit){++rows[n];++total;if(emit)cout<<(flip?B:A)<<" "<<(flip?A:B)<<" "<<midMask<<"\n";}
 }
 if(n==10||n+k==17)return;
 while(possible){
  int x=pop(possible);
  candidates(A,B|bit(x),possible&g[x],n+1,g,guards,addCut(active,1,x,B));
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
 Cuts active=allCuts;
 for(U z=A;z;){int i=pop(z); active=addCut(active,0,i,z);}
 candidates(A,0,second,0,g,guards,active);
}
void recurse(U A,U future,int n){
 if(n==k){selected(A);return;}
 while(n+size(future)>=k){int i=pop(future);recurse(A|bit(i),future&global[i],n+1);}
}
void ready(const Shape& shape){
 for(auto &side:need)for(auto &x:side)for(auto &y:x)y=Need{};
 for(auto &side:allowCuts)for(auto &x:side)for(auto &y:x)y.reset();
 allCuts.reset();
 per.clear();
 global.fill(0);
 init(shape);initCuts(shape);
}
void run(const char* label){
 calls=reps=total=0;
 rows.fill(0);seen.clear();
 recurse(0,first,0);
 cerr<<label<<" k "<<k<<" middle "<<midMask<<" flip "<<flip<<" reps "<<reps<<" calls "<<calls<<" rows "<<total<<" byOpp";
 for(int j=0;j<=10;j++)if(rows[j])cerr<<" "<<j<<":"<<rows[j];
 cerr<<"\n";
}
int main(int argc,char**argv){
 if(argc<3)return 2;
 Shape shape(argv[1]);
 if(string(argv[2])=="--batch"||string(argv[2])=="--count"){
  emit=string(argv[2])=="--batch";
  while(cin>>midMask)for(bool f:{false,true}){
   flip=f;ready(shape);
   for(k=0;k<=8;k++)run(argv[1]);
  }
 }else{
  if(argc<5)return 2;
  k=stoi(argv[2]);assert(0<=k&&k<=8);
  midMask=stoi(argv[3]);flip=stoi(argv[4]);emit=argc>5;
  ready(shape);run(argv[1]);
 }
}
