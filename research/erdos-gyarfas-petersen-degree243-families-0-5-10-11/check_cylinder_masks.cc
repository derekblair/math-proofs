#include <algorithm>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
using Row=std::array<int,16>;
constexpr int HALF=6561,N=HALF*HALF,W=(N+63)/64,small=(HALF+63)/64;
struct Eval{
 std::array<uint8_t,HALF> low{},high{};
 explicit Eval(const Row&r){
  int q=1;
  for(int i=0;i<8;i++,q*=3)for(int j=0;j<q;j++){
   low[q+j]=(low[j]+r[i])%3;low[2*q+j]=(low[j]+2*r[i])%3;
   high[q+j]=(high[j]+r[i+8])%3;high[2*q+j]=(high[j]+2*r[i+8])%3;
  }
 }
 bool zero(int v)const{return (low[v%HALF]+high[v/HALF])%3==0;}
 void clear_nonmatching(std::vector<U>& target,bool want)const{
  U L[3][small]{};
  for(int j=0;j<HALF;j++){
   if(want){int k=(3-low[j])%3;L[k][j>>6]|=U(1)<<(j&63);}
   else for(int k=0;k<3;k++)if((k+low[j])%3)L[k][j>>6]|=U(1)<<(j&63);
  }
  for(int i=0;i<HALF;i++){
   int start=i*HALF,end=start+HALF;
   const U* p=L[high[i]];
   int z=start>>6,offset=start&63;
   U first=offset?((U(1)<<offset)-1):0;
   target[z]&=(p[0]<<offset)|first;
   for(int k=1;k<small;k++){
    U take=(p[k]<<offset)|(offset?p[k-1]>>(64-offset):0);
    int q=z+k;
    if(q==(end-1)>>6){
     unsigned tail=end&63;
     if(tail)take|=~((U(1)<<tail)-1);
    }
    target[q]&=take;
   }
   if(z+small==(end-1)>>6){
    unsigned tail=end&63;
    U last=offset?p[small-1]>>(64-offset):0;
    if(tail)last|=~((U(1)<<tail)-1);
    target[z+small]&=last;
   }
  }
 }
};
int main(){
 int graphs;std::cin>>graphs;assert(graphs>=1&&graphs<=13);
 for(int a=0;a<graphs;a++){
  int id,q,sk;std::cin>>id>>q>>sk;
  std::vector<U> rem(W,~U(0));rem[0]^=1;
  if(N&63)rem.back()=(U(1)<<(N&63))-1;
  int left=N-1;
  for(int z=0;z<sk;z++){
   int v;std::cin>>v;
   assert(0<v&&v<N&&(rem[v>>6]>>(v&63)&1));
   rem[v>>6]^=U(1)<<(v&63);
   --left;
  }
  std::vector<int>sparse;
  bool dense=true;
  for(int z=0;z<q;z++){
   int v,l,r;std::cin>>v>>l>>r;assert(v>0&&v<N);
   std::vector<Eval> cond;cond.reserve(l+r);
   for(int j=0;j<l+r;j++){
    Row M;for(int &x:M){std::cin>>x;assert(0<=x&&x<3);}
    cond.emplace_back(M);assert(cond.back().zero(v)==(j<l));
   }
   if(dense){
    assert((rem[v>>6]>>(v&63))&1);
    auto hit=rem;
    for(int j=0;j<l+r;j++)cond[j].clear_nonmatching(hit,j<l);
    assert((hit[v>>6]>>(v&63))&1);
    for(int j=0;j<W;j++){
     left-=__builtin_popcountll(hit[j]);rem[j]^=hit[j];
    }
    if(left<1000000){
     dense=false;sparse.reserve(left);
     for(int j=0;j<W;j++)for(U x=rem[j];x;x&=x-1)
      sparse.push_back(64*j+__builtin_ctzll(x));
     assert((int)sparse.size()==left);
    }
   }else{
    assert(std::binary_search(sparse.begin(),sparse.end(),v));
    int t=0;
    for(int w:sparse){
     int j=0;while(j<l+r&&cond[j].zero(w)==(j<l))j++;
     if(j<l+r)sparse[t++]=w;
    }
    left=t;sparse.resize(t);
   }
   if((z+1)%250==0)std::cerr<<id<<" "<<z+1<<" "<<left<<std::endl;
  }
  assert(!left);std::cout<<id<<" "<<q<<" "<<left<<std::endl;
 }
}
