#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <map>
#include <unordered_map>
#include <vector>
using U=uint64_t;
int n,w[15],rankval[16]; U goals; constexpr U keep=(1ull<<37)-1;
const int vals[]={5,6,7,9,10,11,12,13,14,15};
std::unordered_map<U,U> oc;
using DP=std::array<U,4>;
void run(int j,const DP& p,U code,int period,int bound){
 unsigned forbid=0;
 for(int t:{8,16,32}){
   int a=t;
   for(int i=j;i>=0&&j-i+1<n;i--){
     if(a<=15&&a>=5)forbid|=1u<<a;
     if(i)a-=w[i-1]-2;
     if(a<5)break;
   }
 }
 int start=(j==0?0:rankval[j+1-period]);
 for(int i=start;i<bound;i++){
   int nextPeriod=(i==start?period:j+1);
   if(j+1==n && n%nextPeriod)continue;
   int a=vals[i]; if(forbid&(1u<<a))continue;
   DP q{};
   if(j==0){q[0]=1;q[3]=1ull<<(a-2);}
   else {
     q[0]=p[0]|p[1]; q[2]=p[2]|p[3];
     q[1]=((p[0]<<(a-2))|(p[1]<<(a-4)))&keep;
     q[3]=((p[2]<<(a-2))|(p[3]<<(a-4)))&keep;
   }
   if(j+1==n)q[3]>>=2;
   if((q[0]|q[1]|q[2]|q[3])&goals)continue;
   w[j]=a;rankval[j+1]=i;
   U h=code+(1ull<<(4*i));
   if(j+1<n){run(j+1,q,h,nextPeriod,bound);continue;}
   bool stop=false;
   for(int start=n-1;start>=2&&!stop;start--){
      int l=2;
      for(int k=start;k<n;k++)l+=w[k]-2;
      for(int k=0;k<start-1;k++){
        l+=w[k]-2;
        if(l==8||l==16||l==32){stop=true;break;}
        if(l>32)break;
      }
   }
   if(!stop)oc[h]+=nextPeriod;
 }
}
int main(int argc,char**argv){
 int kmax=argc==1?15:std::atoi(argv[1]);int bound=(kmax==14?9:10);
 for(int k=5;k<kmax;k++)if(k!=8){
  n=k;oc.clear();goals=0;
  for(int t:{8,16,32})if(t>=n)goals|=1ull<<(t-n);
  run(0,{},0,1,bound);
  std::map<std::vector<int>,U> ordered;
  U cnt=0,all=1;for(int j=0;j<n;j++)all*=bound;
  for(auto [h,c]:oc){
     std::vector<int> b;for(int i=0;i<10;i++)for(int j=0;j<int((h>>(4*i))&15);j++)b.push_back(vals[i]);
     ordered.emplace(std::move(b),c);cnt+=c;
  }
  printf("%d centered %llu surviving %llu, %zu multisets\n",k,(unsigned long long)all,(unsigned long long)cnt,ordered.size());
  for(auto &[r,c]:ordered){for(int y:r)printf("%d ",y);printf(": %llu\n",(unsigned long long)c);}fflush(stdout);
 }
}
