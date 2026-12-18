#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using F=array<int,13>;
using Group=tuple<int,int,int>;
using State=array<Group,2>;
vector<F> duals;
constexpr uint64_t Den=3*(1u<<20);
struct Stat {
 int k=0,x=0,m=0;
 void add(int a){if(a)++k,x^=a,m|=1<<a;}
 uint64_t bnd() const {
  if(k==0)return Den;
  if(k==1)return Den/3;
  return (Den/3)>>(k-2+(x!=0||(k>=3&&popcount(unsigned(m))==1)));
 }
};
using IE=pair<int,int>;
vector<IE> Q(int k,int s){
 vector<IE> X;
 for(int y=1;y<4;y++)if(y!=s){
  if(!k)X.emplace_back(s^y,y);
  else {X.emplace_back(s,y);X.emplace_back(y,y);}
 }
 return X;
}
constexpr uint32_t RM=0x55555555u;
uint32_t nz(uint32_t x){return (x|(x>>1))&RM;}
bool subu(uint32_t a,uint32_t b){return !(nz(a)&~nz(b))&&!(nz(a)&nz(a^b));}
bool compatible(uint32_t a,uint32_t b){return !(nz(a)&nz(b)&nz(a^b));}
bool ok(int c,int f){return !c||c==f;}
struct Witness{unsigned mask;uint32_t req;};
struct Check {
 unsigned full;
 vector<Witness> slots[16];
 vector<uint32_t> minvals;
 unordered_set<uint64_t> V;
 uint64_t nodes=0;
 void visit(unsigned covered,uint32_t req){
  ++nodes;
  for(auto z:minvals)if(subu(z,req))return;
  if(covered==full){
   erase_if(minvals,[&](auto z){return subu(req,z);});
   minvals.push_back(req);return;
  }
  uint64_t key=(uint64_t(covered)<<20)|req;
  if(!V.insert(key).second)return;
  auto bits=full^covered;
  int choose=-1,n=INT32_MAX;
  for(auto w=bits;w;w&=w-1){
   int i=countr_zero(w),m=0;
   for(auto&j:slots[i]){m+=compatible(req,j.req);if(m>=n)break;}
   if(!m)return;
   if(m<n){n=m;choose=i;}
  }
  for(auto&j:slots[choose])if(compatible(req,j.req))visit(covered|j.mask,req|j.req);
 }
};
pair<uint64_t,uint64_t> eval(State const&S,int c1,int c2){
 auto[a,b,k]=S[0];auto[c,d,l]=S[1];
 auto X=Q(k,c1),Y=Q(l,c2);
 int n=X.size()*Y.size();
 Check C;C.full=(1u<<n)-1;
 set<pair<unsigned,uint32_t>> B;
 for(auto &z:duals){
  uint32_t req=0;int j=0;
  for(int i=0;i<13;i++)if(i!=a&&i!=b&&i!=c&&i!=d)req|=z[i]<<(2*j++);
  unsigned mask=0;
  for(int x=0;x<X.size();x++)for(int y=0;y<Y.size();y++)
   if(ok(z[a],X[x].first)&&ok(z[b],X[x].second)&&ok(z[c],Y[y].first)&&ok(z[d],Y[y].second))
    mask|=1u<<(x*Y.size()+y);
  if(mask)B.insert({mask,req});
 }
 for(auto [m,req]:B){
  for(unsigned w=m;w;w&=w-1)C.slots[countr_zero(w)].push_back({m,req});
 }
 for(auto&t:C.slots)sort(t.begin(),t.end(),[](auto&a,auto&b){return popcount(nz(a.req))<popcount(nz(b.req));});
 C.visit(0,0);
 uint64_t A=0;
 for(auto req:C.minvals){
  Stat S;S.add(c1);S.add(c2);
  for(int i=0;i<9;i++)S.add((req>>(2*i))&3);
  A+=S.bnd();
 }
 return {A,C.nodes};
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 vector<pair<int,int>> E;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if((i!=0||j!=1) && (atoi(argv[2]) ? i!=2||j!=3 : i!=0||j!=2))E.push_back({i,j});
 constexpr int p[]={0,2,1,3};
 for(int z=1;z<1024;z++){
  int d[6]={};for(int q=1;q<6;q++)d[q]=(z>>(2*(q-1)))&3;
  F f{};int j=0;for(auto[a,b]:E)f[j++]=p[d[a]^d[b]];
  duals.push_back(f);
 }
 ifstream in(argv[1]);
 int a,b,k,c,d,l;
 int pass=0,n=0;
 uint64_t mx=0,maxnodes=0;
 while(in>>a>>b>>k>>c>>d>>l){
  State S{Group{a,b,k},Group{c,d,l}};
  auto [p,u]=eval(S,1,1);auto [q,v]=eval(S,1,2);
  uint64_t w=3*p+6*q;mx=max(mx,w);maxnodes=max({maxnodes,u,v});
  ++n;pass+=(w<Den);
  cout<<"case "<<a<<" "<<b<<" "<<k<<" "<<c<<" "<<d<<" "<<l<<" "<<w<<" "<<Den<<" states "<<u<<" "<<v<<endl;
 }
 cout<<"passed "<<pass<<"/"<<n<<" max "<<mx<<" den "<<Den<<" nodes "<<maxnodes<<endl;
}
