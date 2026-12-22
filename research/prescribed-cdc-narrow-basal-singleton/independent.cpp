#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
using Type=pair<U,U>;
U translate[64][8][256];
U perm(U x,int s){
 U w=0;for(int i=0;i<8;i++)w|=translate[s][i][(x>>(8*i))&255];return w;
}
U sum(U x,U y){
 if(__builtin_popcountll(x)>__builtin_popcountll(y))swap(x,y);
 U q=0;for(auto v=x;v;v&=v-1)q|=perm(y,__builtin_ctzll(v));return q;
}
using Spec=vector<pair<Type,int>>;
int main(int argc,char**argv){
 if(argc!=2)return 1;
 for(int s=0;s<64;s++)for(int i=0;i<8;i++)for(int a=1;a<256;a++)
  translate[s][i][a]=translate[s][i][a&(a-1)]|(1ULL<<((8*i+__builtin_ctz(a))^s));
 ifstream in(argv[1]);
 int type,group,n,m,solved=0;
 while(in>>type>>group>>n>>m){
  vector<Spec>A;
  vector<vector<pair<int,int>>> B;map<Type,int> C;vector<Type> E;
  for(int i=0;i<n+m;i++){
   int k;in>>k;Spec V;vector<pair<int,int>> W;
   for(int j=0;j<k;j++){
    U a,b;int count;in>>a>>b>>count;
    if(group<64)assert(a<(1ULL<<group)&&b<(1ULL<<group));
    V.push_back({{a,b},count});
    if(i>=n){
      Type q{a,b};auto h=C.emplace(q,E.size());if(h.second)E.push_back(q);
      W.push_back({h.first->second,count});
    }
   }
   if(i<n)A.push_back(move(V));else B.push_back(move(W));
  }
  int least=1024;U tried=0;
  for(auto const& x:A){
   vector<int> C;
   for(auto [s,t]:E){
    int z=0;for(auto [uv,w]:x)z+=w*__builtin_popcountll(sum(uv.first,t)|sum(uv.second,s));
    C.push_back(z);
   }
   for(auto const& y:B){
    int z=0;for(auto [i,k]:y)z+=k*C[i];
    least=min(least,z);++tried;
   }
  }
  map<int,int> target{{44,500},{35,420},{45,550},{55,572}};
  if(least!=target.at(type))return 2;
  cout<<"independent full spectral rectangle "<<type<<" comparisons "<<tried<<" exact minimum "<<least<<endl;
  ++solved;
 }
 if(solved!=4)return 3;
}
