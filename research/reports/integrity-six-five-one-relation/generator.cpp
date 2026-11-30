#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using W=uint64_t;
constexpr U bit(int i){return U(1)<<i;}
int size(U b){return __builtin_popcount(b);}
int pop(U& z){int i=__builtin_ctz(z);z&=z-1;return i;}
U first=0,second=0;
struct Need{U one=0,two=0;int t1=0,t2=0;bool automatic=false;};
array<array<array<Need,32>,32>,2> need;
array<array<int,32>,6> per{};
array<U,32> global{};
std::unordered_set<U> seen;
array<W,11> rows{};
bool middle=false,emit=false;
int k=0;W calls=0,reps=0,total=0;
bool valid(const Need &q,U b) {
 return q.automatic||size(q.one&b)+q.t1>=2||size(q.two&b)+q.t2>=2;
}
void init(){
 for(int i=1;i<32;i++){
  if(!(i&2)||(i&1)) first|=bit(i); // anchor support below an upper outsider is a down-set
  if(!(i&1)||(i&2)) second|=bit(i); // anchor support above a lower outsider is an up-set
 }
 array<int,5> p{0,1,2,3,4}; int a=0;
 do{for(int x=1;x<32;x++)for(int j=0;j<5;j++)if(x>>j&1)per[a][x]|=1<<p[j];++a;}
 while(next_permutation(p.begin()+2,p.end()));
 for(int side=0;side<2;side++)
  for(int i=1;i<32;i++)for(int j=i+1;j<32;j++){
   auto &q=need[side][i][j];
   q.automatic=max(size(i&~j),size(j&~i))>=2;
   for(int b=1;b<32;b++){
    if((b&i)&&!(b&j))q.one|=bit(b);
    if((b&j)&&!(b&i))q.two|=bit(b);
   }
   // For the upper side, y (bit 1) links to the center as a predecessor.
   // For the lower side, x (bit 0) links to the center as a successor.
   int middleSignature=side==0?2:1;
   q.t1=middle&&bool((i&~j)&middleSignature);
   q.t2=middle&&bool((j&~i)&middleSignature);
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
  if(hit){++rows[n];++total;if(emit)cout<<A<<" "<<B<<" "<<int(middle)<<"\n";}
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
 if(argc<3)return 2;
 k=stoi(argv[1]);assert(0<=k&&k<=8);middle=stoi(argv[2]);emit=argc>3;
 init();assert(size(first)==23&&size(second)==23);
 recurse(0,first,0);
 cerr<<"k "<<k<<" middle "<<middle<<" reps "<<reps<<" calls "<<calls<<" rows "<<total<<" byOpp";
 for(int j=0;j<=10;j++)if(rows[j])cerr<<" "<<j<<":"<<rows[j];
 cerr<<"\n";
}
