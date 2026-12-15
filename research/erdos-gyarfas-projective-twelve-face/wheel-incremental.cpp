#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
int n,w[12];std::map<std::vector<int>,uint64_t> C;
bool bad(int x){return x==8||x==16||x==32;}
uint64_t goals=0;constexpr uint64_t keep=(1ull<<37)-1;
using DP=std::array<uint64_t,4>;  // first, last selected bits
void go(int j, DP p, const std::vector<int>& vals){
    for(int a:vals){
      w[j]=a;int v=2;bool stop=false;
      for(int i=j;i>=0&&j-i+1<n;--i){v+=w[i]-2;if(bad(v)){stop=true;break;}}
      if(stop)continue;
      DP q{};
      if(j==0){q[0]=1; q[3]=1ull<<(a-2);}
      else for(int f:{0,1}){
          q[2*f]=p[2*f]|p[2*f+1];
          q[2*f+1]=((p[2*f]<<(a-2))|(p[2*f+1]<<(a-4)))&keep;
      }
      if(j+1==n)q[3]>>=2;
      if((q[0]|q[1]|q[2]|q[3])&goals)continue;
      if(j+1<n){go(j+1,q,vals);continue;}
      for(int i=1;i<n&&!stop;i++){int z=2;for(int k=0;k<n-1;k++){z+=w[(i+k)%n]-2;if(bad(z)){stop=true;break;}}}
      if(stop)continue;
      std::vector<int> x(w,w+n);std::sort(x.begin(),x.end());C[x]++;
    }
}
int main(){
for(int max:{11,12}){
 std::vector<int> v{5,6,7,9,10,11};if(max==12)v.push_back(12);
 for(int k:v){n=k;C.clear();goals=0;for(int z:{8,16,32})if(z>=k)goals|=1ull<<(z-k);
  go(0,{},v);uint64_t cnt=0,all=1;for(auto &p:C)cnt+=p.second;for(int j=0;j<n;j++)all*=v.size();
  printf("%d centered %llu surviving %llu, %zu multisets\n",k,(unsigned long long)all,(unsigned long long)cnt,C.size());
  for(auto &[r,c]:C){for(int y:r)printf("%d ",y);printf(": %llu\n",(unsigned long long)c);}fflush(stdout);}
}
}
