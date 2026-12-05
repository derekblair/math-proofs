#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using R=array<int,128>;
int parity(int x){return popcount(unsigned(x))&1;}
void H(R& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){
 int v=a[x],w=a[x|d];a[x]=v+w;a[x|d]=v-w;
}}
bool pal(int x){x=abs(x);return x==4||x==12||x==20||x==36;}
bool moment(int k,array<int,128> opts,int a0){
 using Bit=bitset<1793>;
 const int odd=k&1, scale=odd?8:4, target=128*(k-odd)/scale,base=128*k;
 array<Bit,225> state{}, next{};
 int minEnergy=0,maxEnergy=0,minSum=0,maxSum=0;state[0].set(base);
 sort(opts.begin(),opts.end(),[](int a,int b){return popcount(unsigned(a))<popcount(unsigned(b));});
 for(int mask:opts){
  assert(mask);
  if(popcount(unsigned(mask))==1){
   int t=k-2*countr_zero(unsigned(mask));
   int e=(t*t-odd)/scale;
   minEnergy+=e;maxEnergy+=e;minSum+=t;maxSum+=t;
   if(minEnergy>target)return false;
   continue;
  }
  for(auto& v:next)v.reset();
  int lo=target+1,hi=-1;
  for(unsigned b=mask;b;b&=b-1){
   int t=k-2*countr_zero(b),e=(t*t-odd)/scale;
   for(int i=0;i<=min(maxEnergy-minEnergy,target-minEnergy-e);i++)if(state[i].any()){
    int j=i+e;lo=min(lo,j);hi=max(hi,j);
    if(t>=0)next[j]|=(state[i]<<t);else next[j]|=(state[i]>>(-t));
   }
  }
  if(hi<0)return false;
  for(int j=lo;j<=hi;j++)state[j-lo]=next[j];
  if(hi-lo<maxEnergy-minEnergy)for(int j=hi-lo+1;j<=maxEnergy-minEnergy;j++)state[j].reset();
  maxEnergy=minEnergy+hi;minEnergy+=lo;
 }
 assert(minSum==maxSum);
 if(target<minEnergy||target>maxEnergy)return false;
 const auto& b=state[target-minEnergy];
 for(int f=-1;f<=1;f++)if(!a0||f==0||f==a0){
  int i=base+128*f-minSum;if(i>=0&&i<=2*base&&b.test(i))return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==3);int s=stoi(argv[1]),T=stoi(argv[2]);assert(9<=s&&s<=14&&0<=T&&T<=7);
 vector<int>E(s-8),S(s-8);array<long long,8> counts{};
 while(cin>>E[0]){
  for(int j=1;j<s-8;j++)cin>>E[j];for(int&v:S)cin>>v;assert(cin);
  R a{};for(int x:{0,1,2,4,8,16,32,64})a[x]=1;
  for(int j=0;j<s-8;j++){assert(0<E[j]&&E[j]<128&&!a[E[j]]&&(S[j]==1||S[j]==-1));a[E[j]]=S[j];}
  H(a);int xr=0,w=0;for(int x=0;x<128;x++)if((a[x]=(1-a[x]+129)%3-1)!=0){xr^=x;++w;}
  R A=a;H(A);
  for(int k=w%2;k<=T;k+=2)for(int b=0;b<2;b++){
   R q{},opts{};int mn=0,mx=0;bool ok=true;
   for(int y=0;y<128;y++){
    int j=b^parity(xr&y),u=INT32_MAX,v=INT32_MIN;
    for(int p=j;p<=k;p+=2){int t=k-2*p;if(pal(2*A[y]-6*t)){opts[y]|=1<<p;u=min(u,A[y]*t);v=max(v,A[y]*t);}}
    if(!opts[y]){ok=false;break;}
    mn+=u;mx+=v;q[y]=((2*A[y]-6*(k-2*j))&15)==4;
   }
   if(!ok||mn>128*k||mx<128*k)continue;
   for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)q[x]^=q[x^d];
   for(int x=0;x<128;x++)if(popcount(unsigned(x))>2&&q[x])ok=false;
   if(!ok||!moment(k,opts,a[0]))continue;
   ++counts[k];cout<<s<<" 7 "<<w<<' '<<k<<" full";
   for(int x:E)cout<<' '<<x;for(int x:S)cout<<' '<<x;cout<<' '<<b<<'\n';
  }
 }
 for(int k=0;k<=T;k++)cerr<<k<<' '<<counts[k]<<'\n';
}
