#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
long long gcd2(long long a,long long b){return std::gcd(a,b);}
int main(int argc,char**argv){
 int n=atoi(argv[1]), d=atoi(argv[2]),lone=d-n;
 assert(d<=12&&lone>=0&&lone<=1);
 // int_0^1 x^k(1-x)^(n-k) dx = k!(n-k)!/(n+1)!
 // If cut=t<1/2, use integral numerator by binomial expansion.
 long long C[14][14]={},fact[14]={1};for(int i=0;i<14;i++){C[i][0]=C[i][i]=1;for(int j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];if(i)fact[i]=fact[i-1]*i;}
 long long scale=1;for(int k=1;k<=n+1;k++)scale=lcm(scale,static_cast<long long>(k));
 if(lone)scale<<=(n+1);else scale=fact[n+1];
 long long w[14]={};
 for(int k=0;k<=n;k++){
    if(!lone)w[k]=fact[k]*fact[n-k];
    else for(int j=0;j<=n-k;j++){
      int a=k+j+1; w[k]+=((j%2)?-1:1)*C[n-k][j]*(scale/(a*(1LL<<a)));
    }
 }
 string s,rec;long long minimum=LLONG_MAX,num=0,multip=0; vector<long long> I(1<<n);
 while(getline(cin,s)){
  if(s.empty()||s[0]=='>')continue;
  assert(s[0]-63==n);int e=0;unsigned a[16]={};
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,e++)if((s[e/6+1]-63)>>(5-e%6)&1){a[i]|=1<<j;a[j]|=1<<i;}
  long long p=w[0];I[0]=1;
  for(int S=1;S<(1<<n);S++){
    int x=__builtin_ctz(S);
    if((I[S]=I[S&(S-1)]&&!(a[x]&unsigned(S))))p+=w[__builtin_popcount(unsigned(S))];
  }
  ++num;if(p<minimum){minimum=p;rec=s;multip=1;}else if(p==minimum)multip++;
 }
 assert(num);auto g=gcd2(minimum,scale);
 cout<<n<<","<<lone<<" graphs "<<num<<" min "<<minimum/g<<"/"<<scale/g<<" achievers "<<multip<<" "<<rec<<"\n";
}
