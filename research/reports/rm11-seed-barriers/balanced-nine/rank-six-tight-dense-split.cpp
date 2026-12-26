#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
struct Bits{U p,n;};
Bits upd(Bits a,U m){U z=~(a.p|a.n);return {(z&~m)|(a.n&m),(a.p&~m)|(z&m)};}
struct Shape{U support,neg;};
using Bank=unordered_map<U,vector<Shape>>;
array<U,32>M{};
array<Bank,33>C;
array<vector<pair<U,unsigned>>,33> small;
int main(int argc,char**argv){
 assert(argc==4);
 const int n=atoi(argv[1]),b=atoi(argv[2]),cap=atoi(argv[3]),a=n-b;
 assert(6<=a&&a<=18&&1<=b&&b<=8);
 for(int x=0;x<32;x++)for(int j=0;j<32;j++)if(popcount(unsigned(x&j))&1)M[x]|=1u<<j;
 auto addB=[&](auto&& self,int i,int d,Bits bits,U S,U s)->void{
  if(d==0){
   U y=bits.p|bits.n;int b=popcount(y);
   if(b<=cap)C[b][y].push_back({S,s});
   return;
  }
  for(;i<=32-d;i++){
   self(self,i+1,d-1,upd(bits,M[i]),S|(1u<<i),s);
   self(self,i+1,d-1,upd(bits,~M[i]),S|(1u<<i),s|(1u<<i));
  }
 };
 addB(addB,1,b-1,{~0u,0},1,0);
 for(int j=0;j<=cap;j++)for(auto &[m,L]:C[j])small[j].emplace_back(m,L.size());
 unordered_map<U,V> memo;
 auto visit=[&](U F,auto&& emit)->void{
  int a=popcount(F);
  static const auto comb=[](){
   array<array<V,33>,33>C{};
   for(int i=0;i<=32;i++){C[i][0]=C[i][i]=1;for(int j=1;j<i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
   return C;
  }();
  for(int b=0;b<=cap;b++){
   if(C[b].empty()||2*max(a,b)-min(a,b)>cap)continue;
   int I=(2*(a+b)-cap+2)/3;
   V cost=0;
   for(int i=max(0,I);i<=min(a,b);i++)if(b-i<=32-a)
    cost+=comb[a][i]*comb[32-a][b-i];
   if(C[b].size()<=cost){
    for(auto [B,m]:small[b])if(popcount(F&B)>=I)emit(C[b].at(B));
   }else{
    // Vary the intersector of size at least I and add its exterior bits.
    auto pick=[&](auto&& self,U pool,int k,U accum,auto&& emit)->void{
     if(k==0){emit(accum);return;}
     for(;pool;pool&=pool-1){
      if(popcount(pool)<k)break;
      U x=pool&-pool;
      self(self,pool^x,k-1,accum|x,emit);
     }
    };
    for(int i=max(0,I);i<=min(a,b);i++){
     pick(pick,F,a-i,0,[&](U rem){
      pick(pick,~F,b-i,F^rem,[&](U B){
       auto hit=C[b].find(B);if(hit!=C[b].end())emit(hit->second);
      });
     });
    }
   }
  }
 };
 vector<int>D;
 U base=1;Bits init{~0u,0};
 for(int x=1;x<32;x++)if(popcount(unsigned(x))==1){init=upd(init,M[x]);base|=1u<<x;}else D.push_back(x);
 V trials=0,matchesA=0,pairs=0;
 set<pair<V,V>> shapes;
 auto scan=[&](auto&& self,int lo,int d,Bits q,U S,U sign)->void{
  if(!d){
   trials++;
   U F=q.p|q.n;
   if(popcount(F)>cap)return;
   if(memo.count(F))return;
   V v=0;
   visit(F,[&](const vector<Shape>& L){
    v+=L.size();
    for(auto m:L)shapes.emplace(V(S)|(V(m.support)<<32),V(sign)|(V(m.neg)<<32));
   });
   matchesA+=v!=0;pairs+=v;
   if(!v&&memo.size()<1048576)memo.emplace(F,0);
   return;
  }
  for(;lo<=(int)D.size()-d;lo++){
   int x=D[lo];
   self(self,lo+1,d-1,upd(q,M[x]),S|(1u<<x),sign);
   self(self,lo+1,d-1,upd(q,~M[x]),S|(1u<<x),sign|(1u<<x));
  }
 };
 if(b==2&&cap<=18){
  // B is exactly a spectral hyperplane. If A has no coefficient on its
  // complement, the spatial pairs are signed copies; otherwise the
  // complement has one coefficient, and every spatial pair is occupied.
  for(int d=1;d<32;d++)for(int p=0;p<2;p++){
   U B=p?M[d]:~M[d],U0=1u|(1u<<d),Us=p?1u<<d:0;
   auto add=[&](U S,U sg){
    trials++;
    if((S&base)!=base||(sg&base))return;
    Bits v{};for(U z=S;z;z&=z-1){int x=countr_zero(z);v=upd(v,(sg>>x&1)?~M[x]:M[x]);}
    U F=v.p|v.n;
    if(2*(popcount(F)+16)-3*popcount(F&B)>cap)return;
    shapes.emplace(V(S)|(V(U0)<<32),V(sg)|(V(Us)<<32));
   };
   vector<pair<int,int>> loc;
   for(int x=0;x<32;x++)if(x<(x^d))loc.emplace_back(x,x^d);
   if(a%2==0){
    auto pair=[&](auto&& self,int k,int left,U S,U sg)->void{
     if(left<0||left>16-k)return;
     if(k==16){add(S,sg);return;}
     auto [x,y]=loc[k];U X=1u<<x,Y=1u<<y,Z=X|Y;
     if(!(Z&base))self(self,k+1,left,S,sg);
     for(int s:{0,1}){
      U Q=(s?X:0)|((s^p)?Y:0);
      if(!(Q&base))self(self,k+1,left-1,S|Z,sg|Q);
     }
    };
    pair(pair,0,a/2,0,0);
   }
   if(cap==18&&a==16){
    for(int j=0;j<32;j++)if(!(B>>j&1))for(int s:{0,1}){
     auto trans=[&](auto&& self,int k,U S,U sg)->void{
      if(k==16){add(S,sg);return;}
      auto [x,y]=loc[k];U X=1u<<x,Y=1u<<y,Z=X|Y;
      if((Z&base)==Z)return;
      int c=s^(popcount(unsigned(j&x))&1);
      if(!(Y&base)&&(!(X&base)||!c))self(self,k+1,S|X,sg|(c?X:0));
      int e=c^p^1;
      if(!(X&base)&&(!(Y&base)||!e))self(self,k+1,S|Y,sg|(e?Y:0));
     };
     trans(trans,0,0,0);
    }
   }
  }
 }else if(any_of(C.begin(),C.end(),[](auto& Z){return !Z.empty();}))scan(scan,0,a-6,init,base,0);
 cerr<<"n "<<n<<" small side "<<b<<": "<<trials<<" tries, "<<memo.size()<<" masks, "<<matchesA<<" shapes, "<<pairs<<" pairs, "<<shapes.size()<<" distinct signed forms"<<endl;
 for(auto [S,s]:shapes)cout<<S<<' '<<s<<endl;
}
