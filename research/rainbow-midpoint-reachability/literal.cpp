#include <array>
#include <vector>
#include <unordered_set>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
int main(){
  array<int,16> row;for(int i=0;i<16;++i)row[i]=i;
  vector<vector<pair<int,int>>> F;
  for(int k=0;k<15;++k){
    F.emplace_back();for(int i=0;i<8;++i)F.back().emplace_back(row[i],row[15-i]);
    int x=row[15];for(int j=15;j>1;--j)row[j]=row[j-1];row[1]=x;
  }
  array<int,8>C={0,1,2,5,6,8,9,11};array<int,16> d{},p{};p[0]=1;
  for(int i=1;i<16;++i)p[i]=3*p[i-1];
  unordered_set<int>S,T;
  auto go=[&](auto&& self,int k,int sig)->void{
    if(k==8){S.insert(sig);if(!d[0])T.insert(sig);return;}
    for(auto [u,v]:F[C[k]])if(d[u]<2&&d[v]<2){
      ++d[u];++d[v];self(self,k+1,sig+p[u]+p[v]);--d[u];--d[v];
    }
  };
  go(go,0,0);
  assert(S.size()==1145639 && T.size()==108319);
  cout<<"literal:"<<' '<<S.size()<<" root-zero "<<T.size()<<'\n';
}
