#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
bool completion(const vector<int>&order,const vector<unsigned>&mask){
 int n=accumulate(order.begin(),order.end(),0),block[10]{},pos[10]{};
 int b[10][10]{},bit=0;bool h[10][10]{};
 vector<pair<int,int>> E;
 for(int k=0,p=0;k<int(order.size());k++)for(int j=0;j<order[k];j++,p++)
  {block[p]=k;pos[p]=j;}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  if(block[i]!=block[j]){b[i][j]=b[j][i]=1u<<bit++;continue;}
  int q=0,w=order[block[i]];
  for(int x=0;x<w;x++)for(int y=x+1;y<w;y++,q++)
   if(pos[i]==x&&pos[j]==y&&(mask[block[i]]>>q&1)){
    h[i][j]=h[j][i]=true; E.push_back({i,j});
   }
 }
 assert(bit<31);
 vector<unsigned> need,forbid;
 for(auto [a,b0]:E)for(auto [c,d]:E)if(block[a]<block[c])
  need.push_back(b[a][c]|b[a][d]|b[b0][c]|b[b0][d]);
 for(int root=0;root<=n-8;root++){
  function<void(int,unsigned,int,unsigned)> go=[&](int x,unsigned R,int depth,unsigned K){
   if(depth==7){if(h[x][root]||b[x][root])forbid.push_back(K|b[x][root]);return;}
   for(unsigned Q=R;Q;Q&=Q-1){int y=lo(Q);
    if(h[x][y]||b[x][y])go(y,R^(Q&-Q),depth+1,K|b[x][y]);
   }
  };
  go(root,((1u<<n)-1)^((1u<<(root+1))-1),0,0);
 }
 sort(forbid.begin(),forbid.end(),[](unsigned x,unsigned y){return bc(x)<bc(y)||(bc(x)==bc(y)&&x<y);});
 forbid.erase(unique(forbid.begin(),forbid.end()),forbid.end());
 vector<unsigned> tight;
 for(unsigned q:forbid)if(none_of(tight.begin(),tight.end(),[&](unsigned p){return (q&p)==p;}))tight.push_back(q);
 unordered_set<unsigned> S;
 function<bool(unsigned)> go=[&](unsigned M){
  if(!S.insert(M).second)return false;
  for(unsigned q:tight)if((M&q)==q)return false;
  for(unsigned p:need)if(!(M&p)){
   for(unsigned Q=p;Q;Q&=Q-1)if(go(M|(Q&-Q)))return true;
   return false;
  }
  return true;
 };
 return go(0);
}
int main(){
 vector<unsigned> F;bool seen[1024]{};
 int b[5][5]{},i=0;for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)b[x][y]=b[y][x]=1<<i++;
 for(unsigned M=0;M<1024;M++)if(!seen[M]){
  array<int,5>P{};iota(P.begin(),P.end(),0);
  do{unsigned Z=0;for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)if(M&b[x][y])Z|=b[P[x]][P[y]];seen[Z]=true;}while(next_permutation(P.begin(),P.end()));
  unsigned cc=1;
  for(int j=0;j<5;j++)for(int x=0;x<5;x++)if(cc>>x&1)for(int y=0;y<5;y++)if(M&b[x][y])cc|=1u<<y;
  if(cc!=31)continue;
  function<bool(unsigned)> p=[&](unsigned S){
   if(!S)return true;int x=lo(S);S&=S-1;
   for(unsigned Q=S;Q;Q&=Q-1)if((M&b[x][lo(Q)])&&p(S^(Q&-Q)))return true;
   return false;
  };
  bool f=true;for(int x=0;x<5;x++)if(!p(31^(1u<<x)))f=false;
  if(f)F.push_back(M);
 }
 int a=0,c=0;for(unsigned M:F)if(bc(M)<=6){assert(!completion({5,3},{M,7}));a++;}
 assert(!completion({3,3,3},{7,7,7}));
 for(size_t x=0;x<F.size();x++)for(size_t y=x;y<F.size();y++)
  if(bc(F[x])+bc(F[y])>=16){assert(!completion({5,5},{F[x],F[y]}));c++;}
 assert(F.size()==9&&a==3&&c==16);
 cout<<"factor-critical five-vertex reps "<<F.size()<<'\n';
 cout<<"unresolved cross completions 0 / "<<a<<"+1+"<<c<<'\n';
}
