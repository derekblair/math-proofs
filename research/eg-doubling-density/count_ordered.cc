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
bool has_path(int u, int v,int length,Mask used) {
 if(length==1)return (neigh[u]>>v)&1u;
 Mask candidates=neigh[u]&~(used|(1u<<v));
 while(candidates){
  int w=countr_zero(candidates);candidates&=candidates-1;
  if(has_path(w,v,length-1,used|(1u<<w)))return true;
 }
 return false;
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
  if(b>=0&&(has_path(a,b,2,1u<<a)||has_path(a,b,6,1u<<a)))return false;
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
