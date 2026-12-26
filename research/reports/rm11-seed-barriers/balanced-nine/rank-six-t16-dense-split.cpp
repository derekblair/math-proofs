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
 const int w=16-n;
 assert(0<=w&&w<=2);
 using Row=array<int,64>;
 struct Form{V q,phase;};
 array<V,64> C6{};
 array<unsigned,64> pm{};
 for(int x=0;x<64;x++){
  int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if((x>>i&1)&&(x>>j&1))pm[x]|=1u<<k;
  for(int y=0;y<64;y++)if(popcount(unsigned(x&y))&1)C6[x]|=1ull<<y;
 }
 vector<Form> forms;
 for(unsigned u=0;u<(1u<<15);u++){
  array<int,6> g{};int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if(u>>k&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  V seen=0,q=0,z=0;
  for(int x=0;x<64;x++){
   int y=0;for(int i=0;i<6;i++)y|=(popcount(unsigned(x&g[i]))&1)<<i;
   seen|=1ull<<y;
   if(popcount(pm[x]&u)&1){q|=1ull<<x;z|=1ull<<y;}
  }
  if(seen!=~0ull)continue;
  if(popcount(q)>32)z=~z;
  forms.push_back({q,z});
 }
 assert(forms.size()==13888);
 vector<V> phases{0};
 if(w==1){phases.push_back(~C6[63]);for(int a=1;a<64;a*=2)phases.push_back(C6[a]);}
 if(w>=2){phases.clear();for(int i=0;i<64;i++){phases.push_back(C6[i]);phases.push_back(~C6[i]);}}
 set<Row> roots; set<pair<V,V>> shapes;
 V lifted=0,real=0;
 auto lift=[&](U S,U s,Shape Q){
  V T=V(S)|(V(Q.support)<<32),D=V(s)|(V(Q.neg)<<32);
  if(w==2){shapes.emplace(T,D);return;}
  for(auto [q,phase]:forms)for(V h:phases){
   V marks=(D^q^h)&T;
   if(popcount(marks)!=w)continue;
   lifted++;
   Row means{};bool ok=true;
   for(int j=0;j<64;j++){
    V y=q^C6[j];int z=16-2*(popcount(y&T)+popcount(y&marks));
    means[j]=-8+((phase>>j&1)?-z:z);
    if(means[j]<-14){ok=false;break;}
   }
   if(ok){real++;roots.insert(means);}
  }
 };
 assert(9<=a&&a<=15&&1<=b&&b<=6);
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
 auto matches=[&](U F)->V{
  auto it=memo.find(F);if(it!=memo.end())return it->second;
  int a=popcount(F);
  V val=0;
  for(int b=0;b<=cap;b++){
   if(C[b].empty()||2*max(a,b)-min(a,b)>cap)continue;
   int I=(2*(a+b)-cap+2)/3;
   if(C[b].size()<=25000){
    for(auto [B,m]:small[b])if(popcount(F&B)>=I)val+=m;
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
       auto hit=C[b].find(B);if(hit!=C[b].end())val+=hit->second.size();
      });
     });
    }
   }
  }
  if(memo.size()<1048576) memo.emplace(F,val);
  return val;
 };
 vector<int>D;
 U base=1;Bits init{~0u,0};
 for(int x=1;x<32;x++)if(popcount(unsigned(x))==1){init=upd(init,M[x]);base|=1u<<x;}else D.push_back(x);
 V trials=0,matchesA=0,pairs=0;
 auto scan=[&](auto&& self,int lo,int d,Bits q,U S,U sig)->void{
  if(!d){
   trials++;
   U F=q.p|q.n;
   if(popcount(F)>cap)return;
   V v=matches(F);matchesA+=v!=0;pairs+=v;
   if(v)for(int b=0;b<=cap;b++){
    if(C[b].empty()||2*max(popcount(F),b)-min(popcount(F),b)>cap)continue;
    for(auto& [B,L]:C[b])if(2*(popcount(F)+b)-3*popcount(F&B)<=cap)
     for(auto p:L)lift(S,sig,p);
   }
   return;
  }
  for(;lo<=(int)D.size()-d;lo++){
   int x=D[lo];
   self(self,lo+1,d-1,upd(q,M[x]),S|(1u<<x),sig);
   self(self,lo+1,d-1,upd(q,~M[x]),S|(1u<<x),sig|(1u<<x));
  }
 };
 if(any_of(C.begin(),C.end(),[](auto& Z){return !Z.empty();}))scan(scan,0,a-6,init,base,0);
 cerr<<"n "<<n<<" small side "<<b<<": "<<trials<<" tries, "<<memo.size()<<" masks, "<<matchesA<<" shapes, "<<pairs<<" pairs, "<<lifted<<" Gram lifts, "<<real<<" real, "<<roots.size()<<" profiles"<<endl;
 for(auto y:roots){for(int a:y)cout<<a<<' ';cout<<endl;}
 for(auto [x,y]:shapes)cout<<x<<' '<<y<<endl;
}
