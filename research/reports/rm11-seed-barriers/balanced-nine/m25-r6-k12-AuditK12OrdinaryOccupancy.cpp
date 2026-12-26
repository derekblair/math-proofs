#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using U=uint64_t;
struct Test{int root;U neg;unsigned valid;};
int main(){
 int n,l,budget,center,J;
 unsigned long long cases=0,nodes=0,leaves=0,scalar=0,weighted=0,occs=0;
 while(std::cin>>n>>l>>budget>>center>>J){
  assert(0<=n&&n<=64&&0<=l&&l<=20&&l<=n&&0<=center&&center<=n&&budget>=0);
  std::array<Test,64>T{};
  U universe=n==64?~U(0):(U(1)<<n)-1,ordinary=center==64?~U(0):(U(1)<<center)-1;
  int target=-J;
  for(auto &a:T){
   assert(bool(std::cin>>a.root>>a.neg)&&!(a.neg&~universe));
   assert((6-a.root+2*l)%4==0);
   target+=(6-a.root+2*l)/4;
   for(int x=0;x<=l;x++){int m=a.root-2*l+4*x;
    if(-18<=m&&m<=6&&(6-m)%4==0)a.valid|=1u<<x;}
   assert(a.valid);
  }
  ++cases;
  std::sort(T.begin(),T.end(),[](auto a,auto b){return std::popcount(a.valid)<std::popcount(b.valid);});
  auto rec=[&](auto self,U remaining,U chosen,int need)->void{
   ++nodes;
   int free=std::popcount(remaining),spent=std::popcount(chosen&ordinary);
   if(need>free||spent+std::max(0,need-std::popcount(remaining&~ordinary))>budget)return;
   bool done=!need||need==free;
   if(done){
    ++leaves;
    if(need)chosen|=remaining;
    int sum=0;
    for(auto& row:T){int k=std::popcount(chosen&row.neg);if(!(row.valid>>k&1))return;sum+=k;}
    ++scalar;
    if(sum==target){
     ++weighted;
     U occ=1;
     for(auto& row:T){
      int m=row.root-2*l+4*std::popcount(chosen&row.neg);
      switch(m){
      case 6:case -18:break;
      case 2:case -14:occ<<=1;break;
      case -2:case -10:occ=(occ<<1)|(occ<<2);break;
      case -6:occ|=occ<<2;break;
      default:assert(false);
      }
     }
     if(occ>>17&1)++occs;
    }
    return;
   }
   for(auto& row:T){
    int c=std::popcount(chosen&row.neg),a=std::popcount(remaining&row.neg);
    int lo=c+std::max(0,need-free+a),hi=c+std::min(need,a);
    unsigned range=((1u<<(hi+1))-1)^((1u<<lo)-1);
    if(!(row.valid&range))return;
   }
   U bit=remaining&-remaining;remaining^=bit;
   self(self,remaining,chosen,need);
   self(self,remaining,chosen|bit,need-1);
  };
  rec(rec,universe,0,l);
 }
 assert(std::cin.eof());
 std::cout<<"independent ordinary cases "<<cases<<" exact nodes "<<nodes<<" terminal sets "<<leaves
          <<" scalar "<<scalar<<" weighted "<<weighted<<" occupancy "<<occs<<'\n';
}
