#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int n=11;
using E=pair<int,int>;
vector<E> chord;
bool forest(const vector<E>& S){
 array<int,n> par{},deg{};iota(par.begin(),par.end(),0);
 auto root=[&](int u){while(par[u]!=u)u=par[u];return u;};
 for(auto [u,v]:S){
  if(++deg[u]>2 || ++deg[v]>2)return false;
  int a=root(u),b=root(v);if(a==b)return false;par[a]=b;
 }
 return true;
}
long long count(const vector<vector<E>>& units){
 long long ans=0;vector<E> stack;
 auto visit=[&](auto&& self, unsigned at)->void{
   if(stack.size()==7){++ans;return;}
   for(unsigned i=at;i<units.size();++i){
    const auto& v=units[i]; if(stack.size()+v.size()>7)continue;
    stack.insert(stack.end(),v.begin(),v.end());
    if(forest(stack))self(self,i+1);
    stack.resize(stack.size()-v.size());
   }
 };
 visit(visit,0);return ans;
}
int main(){
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)if(j-i!=1&&j-i!=n-1)chord.push_back({i,j});
 vector<vector<E>> single,reflection;
 for(auto e:chord){
  single.push_back({e});
  int u=(n-e.first)%n,v=(n-e.second)%n;
  if(u>v)swap(u,v);
  const E mirror={u,v};
  if(e==mirror)reflection.push_back({e});
  else if(e<mirror)reflection.push_back({e,mirror});
 }
 // Every nontrivial rotation has all chord orbits of length 11;
 // because 11 is prime no rotation can fix any 7-chord set.
 // All reflections of an odd cycle are conjugate.
 const long long a=count(single),b=count(reflection);
 assert((a+n*b)%22==0);
 const long long orbits=(a+n*b)/22;
 assert(orbits==311279);
 cout<<"identity "<<a<<", reflection "<<b<<", dihedral orbits "<<orbits<<"\n";
}
