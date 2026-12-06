#include<cstdio>
#include<array>
#include<algorithm>
#include<map>
#include<vector>
#include<bit>
int n,w[11],sums[2048];std::map<std::vector<int>,int> counts;
bool bad(int x){return x==8||x==16||x==32;}
void go(int j){
 if(j==n){
  for(int i=0;i<n;i++){int v=2;for(int s=0;s<n-1;s++){v+=w[(i+s)%n]-2;if(bad(v))return;}}
  unsigned all=(1u<<n)-1;
  for(unsigned m=1;m<=all;m++){sums[m]=sums[m&(m-1)]+w[std::countr_zero(m)]-2; unsigned rot=((m<<1)|(m>>(n-1)))&all;if(bad(n+sums[m]-2*std::popcount(m&rot)))return;}
  std::vector<int>a(w,w+n);std::sort(a.begin(),a.end());counts[a]++;return;
 }
 for(int a:{5,6,7,9,10,11}){
  w[j]=a;int v=2;bool stop=false;
  for(int i=j;i>=0&&j-i+1<n;i--){v+=w[i]-2;if(bad(v)){stop=true;break;}}
  if(!stop)go(j+1);
 }
}
int main(){for(int k:{5,6,7,9,10,11}){n=k;counts.clear();go(0);int t=1,ct=0;for(int i=0;i<n;i++)t*=6;for(const auto& kv:counts)ct+=kv.second;printf("%d centered %d surviving %d, %zu multisets\n",n,t,ct,counts.size());for(const auto& [a,c]:counts){for(int x:a)printf("%d ",x);printf(": %d\n",c);}}}
