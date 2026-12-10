#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;using V=uint64_t;
static string width(U a){string s;do{s+='0'+a%10;a/=10;}while(a);reverse(s.begin(),s.end());return s;}
static V iroot(V n,int k){
 if(!n)return 0;
 V r=powl((long double)n,1.L/k);
 auto fit=[&](V a){V q=1;for(int i=0;i<k;i++){if(q>n/a)return false;q*=a;}return true;};
 while(fit(r+1))++r;
 while(r&&!fit(r))--r;
 return r;
}
struct Pair{V count=0;U sum=0;};
static vector<unsigned> pr;
static vector<vector<U>> prefix;
static Pair count_rough(V L,V H,size_t idx){
 if(L>=H)return {};
 Pair ans{V(L==0),U(L==0)};
 if(idx>=pr.size()||V(pr[idx])*pr[idx]>H)return ans;
 V t=iroot(H,4);
 size_t i=idx;
 for(;i<pr.size()&&pr[i]<=t;++i){
  const V p=pr[i];
  for(V z=p*p;;){
   Pair x=count_rough(L/z,H/z,i+1);
   ans.count+=x.count;ans.sum+=z*x.sum;
   if(z>H/p)break;
   z*=p;
  }
 }
 if(i==pr.size())return ans;
 for(int e=2;e<(int)prefix.size();e++){
  size_t l=upper_bound(pr.begin()+i,pr.end(),iroot(L,e))-pr.begin();
  size_t r=upper_bound(pr.begin()+i,pr.end(),iroot(H,e))-pr.begin();
  if(r<=i)break;
  ans.count+=r-l;
  ans.sum+=prefix[e].at(r)-prefix[e].at(l);
 }
 return ans;
}
int main(int argc,char**argv){
 assert(argc==4);
 const unsigned k=stoul(argv[1]); V L=stoull(argv[2])-1,H=stoull(argv[3])-1;
 assert(1<=L&&L<=H&&H<=10000000000000000ULL);
 const V B=iroot(H,2);
 vector<bool> sieve(B+1);
 for(V i=2;i<=B;i++)if(!sieve[i]){
  if(k%i!=0)pr.push_back(i);
  if(i*i<=B)for(V j=i*i;j<=B;j+=i)sieve[j]=true;
 }
 prefix.resize(64);
 for(int e=2;e<64;e++){
  V b=iroot(H,e);
  auto& vec=prefix[e];size_t n=upper_bound(pr.begin(),pr.end(),b)-pr.begin();
  vec.reserve(n+1);vec.push_back(0);
  for(size_t j=0;j<n;++j){
   V q=1;for(int t=0;t<e;++t)q*=pr[j];
   vec.push_back(vec.back()+q);
  }
 }
 vector<V> factors={1};
 for(V p:{2,3,5})if(k%p==0){
  size_t n=factors.size();
  for(size_t j=0;j<n;++j){
   V q=factors[j];while(q<=H/p){q*=p;factors.push_back(q);}
  }
 }
 Pair A{};
 for(V g:factors){
  Pair x=count_rough((L-1)/g,H/g,0);
  A.count+=x.count;A.sum+=x.count+g*x.sum;
 }
 cout<<"POWER "<<k<<" "<<argv[2]<<" "<<argv[3]<<" candidates "<<A.count<<" sum "<<width(A.sum)<<" prime_entries "<<pr.size()<<endl;
}
