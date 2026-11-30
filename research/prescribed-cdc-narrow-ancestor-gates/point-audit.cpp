#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
int L[4]={0,2,1,3},R[4]={0,3,1,2};
using P=vector<pair<int,int>>;
int cv(int x,int* A){int y=0;for(int i=0;i<4;i++)y|=A[(x>>(2*i))&3]<<(2*i);return y;}
vector<int> decoded(U f){
 vector<int> X;
 for(;f;f&=f-1){
  int x=countr_zero(f),p=x>>3,v=x&7;
  p|=(popcount(unsigned(p))&1)<<3;v|=(1^(popcount(unsigned(v))&1))<<3;
  int y=0;for(int i=0;i<4;i++)y|=(2*(p>>i&1)+(v>>i&1))<<(2*i);
  X.push_back(y);
 }
 return X;
}
struct Row{vector<int>lp,rp;};
int main(int n,char**argv){
 assert(n==2);ifstream in(argv[1]);string line;vector<Row> rows;unordered_set<U> raw;
 while(getline(in,line))if(line.starts_with("RAW ")){
  U f=stoull(line.substr(4),nullptr,16);assert(raw.insert(f).second);Row b;
  for(int x:decoded(f)){b.lp.push_back(cv(x,L));b.rp.push_back(cv(x,R));}
  rows.push_back(move(b));
 }
 assert(rows.size()==2646);
 vector<P> seen{{{1,1}}};
 auto code=[](P const&p){string s;for(auto [x,a]:p){s+=char(x);s+=char(a);}return s;};
 unordered_set<string> have{code(seen[0])};
 uint64_t joins=0;int finals=0;
 for(int i=0;i<seen.size();i++){
  P v=seen[i];bool has[4]{},zero[4]{};
  for(auto [x,a]:v)for(int j=0;j<4;j++)(x>>(2*j)&3?has:zero)[j]=true;
  bool target=true;for(int j=0;j<4;j++)target&=has[j]&&zero[j];finals+=target;
  for(auto const& b:rows){
   ++joins;array<int,256> c{};bool ok=true;int sz=0;
   auto act=[&](int x,int a){if(c[x]) return c[x]==a; c[x]=a;return ++sz<=32;};
   for(auto [q,e]:v){
    int x=cv(q,L),y=cv(q,R),a=L[e],d=R[e];
    for(int j=0;j<b.lp.size();j++) if(!act(x^b.rp[j],a)||!act(y^b.lp[j],d)){ok=false;break;}
    if(!ok)break;
   }
   if(!ok)continue;
   P w;for(int j=0;j<256;j++)if(c[j])w.emplace_back(j,c[j]);
   if(have.insert(code(w)).second)seen.push_back(move(w));
  }
 }
 assert(!finals);
 cout<<"independent full labelled pointed closure "<<seen.size()<<" states "<<joins<<" joins zero all-dirty finals\n";
}
