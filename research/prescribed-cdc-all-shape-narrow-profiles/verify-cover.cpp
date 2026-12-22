#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row{set<int> f;int n,d;};
vector<Row> read(char const* p){
 ifstream in(p);vector<Row> v;
 for(U w;in>>hex>>w;){
  Row r;for(int i=0;i<16;i++){
   if(i)assert(in>>hex>>w);
   while(w){int q=countr_zero(w);w&=w-1;r.f.insert(64*i+q);}
  }
  assert(in>>dec>>r.n>>r.d);assert(r.n==r.f.size());v.push_back(move(r));
 }
 return v;
}
int main(int n,char**argv){
 assert(n==4);
 auto full=read(argv[1]),basis=read(argv[2]);set<set<int>> known;
 for(auto const&r:basis){assert(r.n<=240);assert(known.insert(r.f).second);}
 vector<array<int,6>> perms;
 array<int,6> a{};iota(a.begin(),a.end(),0);do{perms.push_back(a);}while(next_permutation(a.begin(),a.end()));
 ifstream c(argv[3]);int x,y,k,total=0;set<int> have,used;
 while(c>>x>>y>>k){
  assert(0<=x&&x<full.size()&&0<=y&&y<full.size()&&0<=k&&k<720);
  assert(have.insert(x).second&&known.contains(full[y].f)&&full[x].n<=240);used.insert(y);
  for(int f:full[y].f){
   int p=f/32,v=f%32;p|=(popcount(unsigned(p))&1)<<5;v|=(1^(popcount(unsigned(v))&1))<<5;
   int h=0,l=0;for(int j=0;j<6;j++)if(perms[k][j]!=5){
    h|=(p>>j&1)<<perms[k][j];l|=(v>>j&1)<<perms[k][j];
   }
   assert(full[x].f.contains(32*h+l));
  }
  total++;
 }
 for(int i=0;i<full.size();i++)assert(have.contains(i)==(full[i].n<=240));
 assert(used.size()==known.size()&&total==22317&&known.size()==1762&&full.size()==29616);
 cout<<"Independent explicit physical profile subset cover: "<<total<<" exact covers via "<<used.size()<<" realized rows\n";
}
