#include <algorithm>
#include <bit>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
int n,F;
vector<pair<int,int>> E;
vector<int> in, out, D, sums;
void visit(int j,int k,int word){
  cout<<word<<'\n';
  D[0]=sums[0]=0;
  for(int s=1;s<=F;s++){
    int best=0;
    for(int r=s;r;r&=r-1){
      int v=countr_zero(unsigned(r)), rest=s^(1<<v);
      best=max(best,D[rest]+popcount(unsigned(in[v]&rest)));
    }
    D[s]=best;
    sums[s]=sums[s&(s-1)]+popcount(unsigned(out[countr_zero(unsigned(s))]));
  }
  const int I=n*(n-1)/2-k;
  if(D[F]!=I)exit(2);
  vector<int> bad(n);
  for(int s=0;s<=F;s++){
    int a=popcount(unsigned(s));
    if(D[s]+D[F^s]+sums[s]-a*(a-1)/2<I-1)continue;
    for(int r=s;r;r&=r-1)bad[countr_zero(unsigned(r))]|=F^s;
  }
  for(int i=j;i<(int)E.size();i++){
    auto [u,v]=E[i];
    if(bad[v]&(1<<u))continue;
    out[u]^=1<<v;out[v]^=1<<u;in[v]^=1<<u;in[u]^=1<<v;
    visit(i+1,k+1,word|(1<<i));
    out[u]^=1<<v;out[v]^=1<<u;in[v]^=1<<u;in[u]^=1<<v;
  }
}
int main(int argc,char**argv){
  n=argc>1?stoi(argv[1]):8;
  if(n<3||n>8)return 1;
  F=(1<<n)-1;D.resize(F+1);sums.resize(F+1);in.resize(n);out.resize(n);
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){
    in[j]|=1<<i;out[i]|=1<<j;
    if(j-i>1)E.emplace_back(i,j);
  }
  visit(0,0,0);
}
