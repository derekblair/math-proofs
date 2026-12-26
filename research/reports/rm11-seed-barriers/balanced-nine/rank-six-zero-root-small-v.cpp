#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
void had(array<int,64>& a){
 for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(!(x&b)){
   int p=a[x],q=a[x|b];a[x]=p+q;a[x|b]=p-q;
 }
}
int main(){
 uint64_t total_signs=0,total_weights=0;
 for(int k : {4,8,12})for(int r=1;r<=min(k-1,6);++r){
  vector<int> S{0},R,C;
  for(int i=0;i<r;++i)S.push_back(1<<i);
  for(int x=0;x<(1<<r);++x)if(find(S.begin(),S.end(),x)==S.end())R.push_back(x);
  int target=36-k/2;
  if(target%(64>>r)!=0)continue;
  uint64_t ns=0,nt=0,nw=0,nf=0;
  const int n=k-(r+1);
  function<void(int,int)> rec=[&](int first,int sx){
   if(int(C.size())==n){
    if(sx)return;
    ++ns;
    for(unsigned mask=0;mask<(1u<<C.size());++mask){
     ++nt;
     array<int,64> a{};
     uint64_t E=0;
     for(int x:S){a[x]=1;E|=1ULL<<x;}
     for(unsigned i=0;i<C.size();++i){a[C[i]]=1-2*int(mask>>i&1);E|=1ULL<<C[i];}
     had(a); int w=0;
     for(int& x:a){x=(x+64)%3-1;w+=x!=0;}
     if(w!=target)continue;
     ++nw;had(a);
     bool match=true;
     for(int x=0;x<64;++x)if(abs(a[x])!=(E>>x&1?2:6)){match=false;break;}
     if(match){
      ++nf;
      if(nf==1){cerr<<"first for "<<k<<' '<<r<<" : ";for(int i:C)cerr<<i<<',';cerr<<" signs "<<mask<<'\n';}
     }
    }return;
   }
   for(int i=first;i<=int(R.size())-(n-int(C.size()));++i){
    C.push_back(R[i]);rec(i+1,sx^R[i]);C.pop_back();
   }
  };
  int base=0;for(int x:S)base^=x;
  rec(0,base);
  assert(nf==0);total_signs+=nt;total_weights+=nw;
  if(k==12 && r==5)assert(ns==7183&&nt==459712&&nw==61498);
  if(k==12 && r==6)assert(ns==65443&&nt==2094176&&nw==120400);
  cout<<k<<' '<<r<<' '<<ns<<' '<<nt<<' '<<nw<<' '<<nf<<endl;
 }
 assert(total_signs==2554026&&total_weights==181945);
}
