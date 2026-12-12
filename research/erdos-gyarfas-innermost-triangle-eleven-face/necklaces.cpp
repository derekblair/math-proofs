#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
const int W[6]={5,6,7,9,10,11};
int n, a[20], z[2048];
map<vector<int>,uint64_t> rows;
uint64_t tested=0, hit=0;
bool cyc(int x){return x==8||x==16||x==32;}
void emit(int period){
 tested+=period;
 for(int i=0;i<n;i++){
   int l=2;
   for(int j=0;j<n-1;j++){l+=W[a[1+(i+j)%n]]-2;if(cyc(l))return;if(l>32)break;}
 }
 const unsigned full=(1u<<n)-1;
 z[0]=0;
 for(unsigned s=1;s<=full;s++){
  z[s]=z[s&(s-1)]+W[a[1+countr_zero(s)]]-2;
  unsigned p=((s<<1)|(s>>(n-1)))&full;
  if(cyc(n+z[s]-2*popcount(s&p)))return;
 }
 vector<int> row(n);for(int i=0;i<n;i++)row[i]=W[a[i+1]];
 sort(row.begin(),row.end()); rows[row]+=period;hit+=period;
}
void necklaces(int t,int p){
 if(t>n){if(n%p==0)emit(p);return;}
 a[t]=a[t-p];necklaces(t+1,p);
 for(int j=a[t-p]+1;j<6;j++){a[t]=j;necklaces(t+1,t);}
}
int main(){
 for(int k:{5,6,7,9,10,11}){
   n=k;fill(a,a+20,0);rows.clear();tested=hit=0;
   necklaces(1,1);
   uint64_t expected=1;for(int j=0;j<n;j++)expected*=6;
   if(tested!=expected)return 1;
   cout<<n<<" centered "<<tested<<" surviving "<<hit<<", "<<rows.size()<<" multisets\n";
   for(auto &[x,c]:rows){for(auto w:x)cout<<w<<" ";cout<<": "<<c<<"\n";}
   cout.flush();
 }
}
