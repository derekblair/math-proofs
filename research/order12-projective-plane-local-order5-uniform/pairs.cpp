#include <vector>
#include <array>
#include <iostream>
#include <cassert>
using namespace std;
struct M{unsigned long long h,l;int common(M b)const{return __builtin_popcountll(h&b.h)+__builtin_popcountll(l&b.l);}};
using G=array<M,5>;
vector<G> get(){int n;cin>>n;vector<G> a(n);for(auto &g:a)for(auto &m:g)cin>>m.h>>m.l;return a;}
int main(){auto P=get(),Q=get();int n=0;
 for(int i=0;i<(int)P.size();++i)for(int k=0;k<(int)Q.size();++k){
  int cols=0;
  for(auto p:P[i]){
   int one=0;
   for(int j=0;j<5;++j){
    int c=p.common(Q[k][j]);
    if(c==1){if(one||(cols>>j&1))goto bad;one=1;cols|=1<<j;}
    else if(c!=2)goto bad;
   }
   if(!one)goto bad;
  }
  cout<<i<<' '<<k<<'\n';++n;
  bad:;
 }
 assert(cin);
}
