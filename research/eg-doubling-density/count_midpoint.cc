#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask=uint32_t;
array<Mask,26> neigh{};
array<uint64_t,26> ticks{};
int target,D;
vector<array<int,2>> answer;
// A new C8 is equivalent to two length-three half paths to a shared
// midpoint, with disjoint interior masks and no opposite endpoint.
bool halves_forbid(int a,int b) {
 if(neigh[a]&neigh[b])return true;
 if(answer.size()<7)return false;
 array<vector<Mask>,26> by_mid;
 const Mask ab=(1u<<a)|(1u<<b);
 auto enumerate=[&](int src,auto visit){
  for(Mask sm=neigh[src]&~ab;sm;sm&=sm-1){
   int u=countr_zero(sm);Mask base=ab|(1u<<u);
   for(Mask tm=neigh[u]&~base;tm;tm&=tm-1){
    int v=countr_zero(tm);Mask inter=(1u<<u)|(1u<<v);
    for(Mask mm=neigh[v]&~(ab|inter);mm;mm&=mm-1)
     if(visit(countr_zero(mm),inter))return true;
   }
  }
  return false;
 };
 enumerate(a,[&](int m,Mask z){by_mid[m].push_back(z);return false;});
 return enumerate(b,[&](int m,Mask z){
   for(Mask w:by_mid[m])if(!(w&z))return true;
   return false;
 });
}
bool search(int n,int d) {
 ++ticks[n];
 if(n==target)return true;
 auto try_pair=[&](int a,int b,int cost){
  if(d+cost>D)return false;
  const Mask key=(a<0?0:1u<<a)|(b<0?0:1u<<b);
  // In the lexicographically first valid order, commuting adjacent
  // independent insertions have their earlier-neighbor masks sorted.
  if(n>0&&!(key>>(n-1))&&key<neigh[n-1])return false;
  if(b>=0&&halves_forbid(a,b))return false;
  Mask m=0;
  for(int u:{a,b})if(u>=0){neigh[u]|=1u<<n;m|=1u<<u;}
  neigh[n]=m;answer.push_back({a,b});
  if(search(n+1,d+cost))return true;
  answer.pop_back();
  for(int u:{a,b})if(u>=0)neigh[u]&=~(1u<<n);
  neigh[n]=0;
  return false;
 };
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(try_pair(a,b,0))return true;
 for(int a=0;a<n;a++)if(try_pair(a,-1,1))return true;
 return try_pair(-1,-1,2);
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 target=stoi(argv[1]);D=stoi(argv[2]);
 if(target<1||target>25||D<0)return 2;
 bool yes=search(0,0);
 cout<<target<<" "<<D<<" "<<(yes?"witness":"exhausted")<<endl;
 for(int i=0;i<=target;i++)cout<<ticks[i]<<" ";cout<<endl;
 if(yes)for(int i=0;i<target;i++)for(int a:answer[i])if(a>=0)cout<<a<<" "<<i<<endl;
}
