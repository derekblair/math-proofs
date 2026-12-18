#include <array>
#include <vector>
#include <string>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <chrono>
using namespace std;
using Z=__uint128_t;
#ifndef ORDER
#define ORDER 12
#endif
constexpr int pow3i(int d){return d==0?1:3*pow3i(d-1);}
constexpr int N=ORDER,Col=N-1,K=N/2,Dom=pow3i(N),All=(1<<N)-1;
static_assert(N%2==0&&N>=4&&N<=16);

struct E{int endpoints,weight;unsigned touch;Z mask;};
int pow3[N];E adjacent[N][N];
using Paint=array<array<E,K>,Col>;
using Family=array<vector<Z>,N>;
struct Counts{uint64_t nodes=0,tries=0,joins=0,emits=0;};
int roots;
void init(){
 int k=0,p=1;for(int&i:pow3){i=p;p*=3;}assert(p==Dom);
 for(int i=0;i<N;++i)for(int j=i+1;j<N;++j)
   adjacent[i][j]=adjacent[j][i]={(1<<i)|(1<<j),pow3[i]+pow3[j],(1u<<(2*i))|(1u<<(2*j)),(Z)1<<k++};
}
struct State{int key,zeroes,sat;};
struct Half{
 vector<uint8_t> parent=vector<uint8_t>(Dom,0);
 vector<State> cur,next;
 void run(const Paint&P,int a,int b,Counts&ct){
  fill(parent.begin(),parent.end(),0);cur.clear();next.clear();
  cur.push_back({0,All,0});
  for(int c=a;c<b;++c){
   next.clear();const auto &color=P[c];
   for(auto [key,z,sat]:cur){
    for(int j=0;j<K;++j){
     const auto&e=color[j];++ct.tries;
     if(e.endpoints&sat)continue;
     int nz=z&~e.endpoints;if(!(nz&roots))continue;
     int n=key+e.weight;auto &ends=parent[n];
     if(!ends)next.push_back({n,nz,sat|(e.endpoints&~z)});
     ends|=1<<j;
    }
   }
   ct.nodes+=next.size();swap(cur,next);
  }
 }
 template<class Emit> void enumerate(const Paint&P,int from,int c,int key,Z z,Emit&emit)const{
  if(c==from){assert(!key);emit(z);return;}
  unsigned I=parent[key];
  assert(I);
  for(;I;I&=I-1){
   const auto&e=P[c-1][__builtin_ctz(I)];
   enumerate(P,from,c-1,key-e.weight,z|e.mask,emit);
  }
 }
};
Family batched(const Paint&P,Counts& ct){
 static Half L,R;L.run(P,0,K-1,ct);R.run(P,K-1,Col,ct);
 Family out;
 for(auto a:L.cur)for(unsigned u=a.zeroes&roots;u;u&=u-1){
  int r=__builtin_ctz(u),need=Dom-1-2*pow3[r]-a.key;
  ++ct.joins;
  assert(need>=0&&need<Dom);
  if(R.parent[need]){
   auto emitL=[&](Z x){auto emitR=[&](Z y){assert(!(x&y));out[r].push_back(x|y);++ct.emits;};R.enumerate(P,K-1,Col,need,0,emitR);};
   L.enumerate(P,0,K-1,a.key,0,emitL);
  }
 }
 return out;
}
struct Entry{Z z;int prev;};
Family baseline(const Paint&P,Counts& ct){
 static vector<int> first(Dom/3,0),stamp(Dom/3,0);static int epoch=0;
 Family out;
 for(unsigned bits=roots;bits;bits&=bits-1){
  int r=__builtin_ctz(bits),target=Dom/3-1;
  int power[N],p=1;for(int v=0;v<N;++v)if(v!=r){power[v]=p;p*=3;}
  array<array<E,K-1>,Col> Q;
  for(int c=0;c<Col;++c){
   int q=0;
   for(auto e:P[c])if(!(e.endpoints>>r&1)){
    unsigned u=__builtin_ctz(e.endpoints),v=__builtin_ctz(e.endpoints&(e.endpoints-1));
    e.weight=power[u]+power[v];Q[c][q++]=e;
   }
   assert(q==K-1);
  }
  vector<Entry> entry;
  int cap=1;for(int k=0;k<K-1;++k)cap*=K-1;entry.reserve(cap);
  ++epoch;assert(epoch>0);
  auto left=[&](auto&&self,int c,unsigned deg,int key,Z z)->void{
   ++ct.nodes;
   if(c==K-1){int before=stamp[key]==epoch?first[key]:-1;stamp[key]=epoch;first[key]=entry.size();entry.push_back({z,before});return;}
   for(const auto&e:Q[c]){
    ++ct.tries;if(deg&(e.touch<<1))continue;
    self(self,c+1,deg+e.touch,key+e.weight,z|e.mask);
   }
  };
  auto right=[&](auto&&self,int c,unsigned deg,int key,Z z)->void{
   ++ct.nodes;
   if(c==Col){
    int need=target-key;++ct.joins;
    if(stamp[need]==epoch)for(int i=first[need];i!=-1;i=entry[i].prev){out[r].push_back(z|entry[i].z);++ct.emits;}
    return;
   }
   for(const auto&e:Q[c]){
    ++ct.tries;if(deg&(e.touch<<1))continue;
    self(self,c+1,deg+e.touch,key+e.weight,z|e.mask);
   }
  };
  left(left,0,0,0,0);right(right,K-1,0,0,0);
 }
 return out;
}
void render(const Family&F,int id){
 cout<<id;
 for(int r=0;r<N;++r)if(roots>>r&1)cout<<' '<<F[r].size();
 cout<<'\n';
}
int main(int argc,char**argv){
 assert(argc==3);string mode=argv[1];assert(mode=="baseline"||mode=="batch"||mode=="verify");
 roots=stoi(argv[2]);assert(0<roots&&roots<=All);
 init();int id,lab,later=-1;Counts c,ref;
 using Clock=chrono::steady_clock;int64_t nanos=0;
 while(cin>>id>>lab){
  assert(id>later);later=id;
  Paint P;Z used=0;
  for(auto&C:P){int vertices=0;for(auto&e:C){
   int x,y;cin>>x>>y;assert(cin&&x>=0&&x<y&&y<N);
   e=adjacent[x][y];assert(!(used&e.mask)&&!(vertices&e.endpoints));used|=e.mask;vertices|=e.endpoints;
  }assert(vertices==All);}
  auto t=Clock::now();
  Family F=mode=="baseline"?baseline(P,c):batched(P,c);
  nanos+=chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();
  if(mode=="verify"){
   Family C=baseline(P,ref);
   for(int r=0;r<N;++r){sort(F[r].begin(),F[r].end());sort(C[r].begin(),C[r].end());
    assert(F[r]==C[r]&&adjacent_find(F[r].begin(),F[r].end())==F[r].end());
    for(Z f:F[r])for(const auto &C2:P){unsigned nn=0;for(auto e:C2)nn+=bool(f&e.mask);assert(nn==1);}
   }
  }
  render(F,id);
 }
 assert(cin.eof());
 cerr<<"profile "<<mode<<" roots "<<roots<<" nanos "<<nanos<<" nodes "<<c.nodes<<" tries "<<c.tries<<" joins "<<c.joins<<" factors "<<c.emits<<'\n';
}
