#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
using M=__uint128_t;
constexpr int p=71;
const M all=(M(1)<<p)-1;
std::array<M,p> out{};
std::array<std::vector<M>,16> C;
int pop(M m){return __builtin_popcountll((unsigned long long)m)+__builtin_popcountll((unsigned long long)(m>>64));}
int low(M m){return (unsigned long long)m?__builtin_ctzll((unsigned long long)m):64+__builtin_ctzll((unsigned long long)(m>>64));}
void chain(int d,M v,M m){
 assert(d<16);
 if(d>=9) C[d].push_back(v);
 if(d+pop(m)<9)return;
 auto avail=m; while(avail){
   auto z=low(avail); M b=M(1)<<z;
   chain(d+1,v|b,m&out[z]);avail&=~b;
 }
}

std::vector<M> splits(M C,int n){
 std::vector<M> r;
 for(M m=C;m;m=(m-1)&C) if(pop(m)==n)r.push_back(m);
 return r;
}
bool is_chain(M m){
 while(m){
  bool found=false;
  for(M t=m;t;t&=t-1){int k=low(t);M u=M(1)<<k;if(((m^u)&out[k])==(m^u)){m^=u;found=true;break;}}
  if(!found)return false;
 }
 return true;
}
int main(){
 for(int a=0;a<p;a++)for(int i=1;i<p;i++)out[a]|=M(1)<<((a+i*i)%p);
 chain(2,3,out[0]&out[1]); 
 assert(C[9].size()==2);
 for(int i=10;i<16;i++)assert(C[i].empty());
 std::vector<M> all9;
 for(M q:C[9]){
   assert(is_chain(q));
   for(int shift=0;shift<p;shift++)for(M R=out[0];R;R&=R-1){
      auto scale=low(R);M d=0;
      for(M t=q;t;t&=t-1)d|=M(1)<<((low(t)*scale+shift)%p);
      all9.push_back(d);
   }
 }
 std::sort(all9.begin(),all9.end());
 assert(std::unique(all9.begin(),all9.end())==all9.end());
 std::cout<<"normalized chains "<<C[9].size()<<", all chains "<<all9.size()<<"\n";
 auto extend=[&](M x){
    std::vector<M> res;
    for(M y:all9)if((x&y)==x)res.push_back(y^x);
    return res;
 };
 long long counts[5]={};
 for(M aa:C[9])for(M a3:splits(aa,4)){
   auto a2=aa^a3;
   counts[0]++;
   for(M a1:extend(a2)){
      counts[1]++;
      for(M a4:extend(a3)){
         counts[2]++;
         for(M a0:extend(a4)){
           counts[3]++;
           if((a0&a1)||!is_chain(a0|a1))continue;
           counts[4]++;

         }
      }
   }
 }
 assert(counts[4]==0);
 std::cout<<"no 22-point DAG; counts";
 for(auto z:counts) std::cout<<" "<<z;
 std::cout<<"\n";
}
