#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct State{U f,c;int n;};
int supp(U f){
 unsigned s=0;
 for(;f;f&=f-1){
  int x=__builtin_ctzll(f),p=x/8,v=x%8;
  s|=p|v|((__builtin_popcount(p)&1)<<3)|((1^(__builtin_popcount(v)&1))<<3);
 }return s;
}
U clip(U x,int cap){
 U y=0;for(int i=0;i<7;i++){int d=(x>>(5*i))&31;y|=U(5*min(cap,d/5)+min(cap,d%5))<<(5*i);}return y;
}
bool ge(U x,U y){
 for(int i=0;i<7;i++){
  int u=(x>>(5*i))&31,v=(y>>(5*i))&31;
  if(u/5<v/5||u%5<v%5)return false;
 }return true;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 for(int cap:{4,3,2}){
  map<pair<U,U>,int> S;ifstream f(argv[1]);U x,y;int n;
  while(f>>hex>>x>>y>>dec>>n){auto p=pair{x,clip(y,cap)};if(S.contains(p))S[p]=min(S[p],n);else S[p]=n;}
  array<vector<State>,16>A;
  for(auto [p,n]:S)A[supp(p.first)].push_back({p.first,p.second,n});
  array<int,5>a{},b{};
  for(int z=1;z<16;z++){
   auto& t=A[z];int k=__builtin_popcount(z);a[k]+=t.size();
   sort(t.begin(),t.end(),[](const State& x,const State& y){
      if(__builtin_popcountll(x.f)!=__builtin_popcountll(y.f))
       return __builtin_popcountll(x.f)<__builtin_popcountll(y.f);
      return tuple{x.f,~x.c}<tuple{y.f,~y.c};
   });
   vector<State>P;
   for(auto x:t){
    bool dominated=false;
    for(auto y:P)if(!(y.f&~x.f)&&ge(y.c,x.c)){dominated=true;break;}
    if(!dominated){P.push_back(x);++b[k];}
   }
  }
  for(int k=1;k<=4;k++)cout<<"cap "<<cap<<" support "<<k<<" states "<<a[k]<<" frontier "<<b[k]<<"\n";
 }
}
