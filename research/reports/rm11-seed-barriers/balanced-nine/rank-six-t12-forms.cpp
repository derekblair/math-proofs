#include <algorithm>
#include <array>
#include <bit>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int chi(int a,int b){return 1-2*(popcount(unsigned(a&b))&1);}
int main(){
 for(int n=6;n<=12;n++)for(int r=3;r<=6;r++)if((1<<r)>=n&&r<n){
  vector<int> B{0},E,D;
  for(int j=0;j<r;j++)B.push_back(1<<j);
  for(int a=0;a<(1<<r);a++)if(find(B.begin(),B.end(),a)==B.end())D.push_back(a);
  int k=n-r-1;
  array<int,64> W{};
  for(int a=0;a<(1<<r);a++)for(int x:B)W[a]+=chi(a,x);
  map<int,int> bins;
  function<void(int)> rec=[&](int lo){
   if((int)E.size()==k){
    int nz=0;for(int a=0;a<(1<<r);a++)nz+=W[a]%3!=0;
    bins[nz*(64>>r)]++;
    return;
   }
   for(int j=lo;j<=(int)D.size()-k+(int)E.size();j++){
    E.push_back(D[j]);
    for(int a=0;a<(1<<r);a++)W[a]+=chi(a,D[j]);
    rec(j+1);
    for(int a=0;a<(1<<r);a++)W[a]-=2*chi(a,D[j]);
    rec(j+1);
    for(int a=0;a<(1<<r);a++)W[a]+=chi(a,D[j]);
    E.pop_back();
   }
  };
  rec(0);
  cout<<"w="<<12-n<<" r="<<r<<" min="<<bins.begin()->first;
  for(auto [x,n]:bins)if(x<=24)cout<<" "<<x<<":"<<n;
  cout<<endl;
 }
}
