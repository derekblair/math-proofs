#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=__uint128_t;
string s(U n){string x;do{x+=char('0'+n%10);n/=10;}while(n);reverse(x.begin(),x.end());return x;}
struct Stats { U V,E; U cost() const {return E-V+1;} };
int pop(int x){return __builtin_popcount((unsigned)x);}
Stats count(int b, int r, const vector<int>& all){
 vector<int> bits;
 for(int k=0;k<12;k++) if(b>>k&1)bits.push_back(k);
 int m=bits.size(),n=1<<m,full=n-1;
 vector<int> compressed(1<<12), any(n);
 for(int j=0;j<(1<<12);j++){
  int c=0; for(int i=0;i<m;i++) if(j>>bits[i]&1)c|=1<<i;
  compressed[j]=c;
 }
 for(int a:all){int c=compressed[a];any[c]=c;}
 for(int p=1;p<n;p*=2)for(int z=0;z<n;z++)if(z&p)any[z]|=any[z^p];
 vector<char> legal(n); vector<int> legal_masks;
 for(int j=0;j<n;j++)if((legal[j]=any[j]==j))legal_masks.push_back(j);
 assert(legal[0]&&legal[full]);
 vector<vector<int>> levels(m+1);
 for(int z=1;z<n;z++)levels[pop(z)].push_back(z);
 vector<pair<int,int>> edges;
 int todead=0;
 for(int x:legal_masks){
  vector<int> selected;
  int avail=full^x;
  for(int z=avail;z;z=(z-1)&avail)if(legal[x|z])selected.push_back(z);
  sort(selected.begin(),selected.end(),[](int a,int b){return pop(a)<pop(b);});
  vector<int> minimal;
  for(int z:selected){
    if(any_of(minimal.begin(),minimal.end(),[&](int a){return (z&a)==a;}))continue;
    minimal.push_back(z);edges.emplace_back(x,x|z);todead+=(x|z)==full;
  }
 }
 auto build=[&](bool subsets){
   vector<vector<U>> layers(r+1, vector<U>(n,1));
   for(int i=1;i<=r;i++){
      auto & row=layers[i];
      for(int z=0;z<n;z++)row[z]=legal[z]?layers[i-1][z]:0;
      for(int p=1;p<n;p*=2)for(int z=0;z<n;z++)if(bool(z&p)==subsets)row[z]+=row[z^p];
   }
   return layers;
 };
 auto A=build(false),B=build(true);
 U total=0;
 for(auto [x,y]:edges)for(int k=1;k<=r;k++)total+=A[k-1][y]*B[r-k][x];
 return {A[r][0]-1,total-todead};
}
int main(){
 vector<int> supports;
 for(int z=4095;z>=0;z--)if(pop(z)==6&&supports.size()<512)supports.push_back(z);
 vector<Stats> costs(4096);
 for(int z=1;z<4096;z++) costs[z]=count(z,31,supports);
 for(int z=1;z<4096;z++) cout<<"block "<<z<<" "<<s(costs[z].V)<<" "<<s(costs[z].E)<<" "<<s(costs[z].cost())<<"\n";
 vector<vector<U>> dp(4096,vector<U>(13,~U(0)));vector<vector<int>> choice(4096,vector<int>(13));
 dp[0][0]=0;
 for(int z=1;z<4096;z++){
   int first=z&-z;
   for(int y=z;y;y=(y-1)&z)if(y&first){
      for(int k=1;k<=pop(z);k++)if(dp[z^y][k-1]!=~U(0)){
         U c=dp[z^y][k-1]+costs[y].cost();
         if(c<dp[z][k]){dp[z][k]=c;choice[z][k]=y;}
      }
   }
 }
 for(int k=1;k<=12;k++){
   U c=dp[4095][k];
   cout<<"opt "<<k<<" words "<<s(c)<<" bytes "<<s(32*c)<<" blocks";
   int j=k,z=4095;
   while(j){
      int y=choice[z][j];assert(y);
      cout<<" {"; bool init=true;
      for(int i=0;i<12;i++)if(y>>i&1){if(!init)cout<<",";init=false;cout<<i;}
      cout<<"}";z^=y;j--;
   }
   cout<<"\n";
 }
}
