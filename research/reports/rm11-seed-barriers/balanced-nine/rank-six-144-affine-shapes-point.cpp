#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,64>;
using K=array<U,64>;
int N;
array<U,63> hyper;
struct Rep{U set;W basis;K key;};
K pointkeys(U S){
 array<int,64> d{};
 for(U p=S;p;p&=p-1)for(U z=p&(p-1);z;z&=z-1)
  d[countr_zero(p)^countr_zero(z)]++;
 K key{};
 for(U p=S;p;p&=p-1){
  int x=countr_zero(p);
  for(U q=S^(1ull<<x);q;q&=q-1){
   int k=d[x^countr_zero(q)];
   assert(1<=k&&k<=10);key[x]+=1ull<<(5*(k-1));
  }
 }
 return key;
}
W order(U S,K key){
 W a{};a[0]=countr_zero(S);
 for(U v=S;v;v&=v-1){
  int j=countr_zero(v);if(key[j]<key[a[0]])a[0]=j;
 }
 U seen=1ull<<a[0];
 for(int d=1;d<N;d*=2){
  int b=-1,count=-1;
  for(U Q=S&~seen;Q;Q&=Q-1){
   int j=countr_zero(Q),x=j^a[0],n=0;
   for(int i=0;i<d;i++)n+=S>>(a[i]^x)&1;
   if(n>count||(n==count&&key[j]<key[a[0]^b])){count=n;b=x;}
  }
  assert(b>0);
  for(int i=0;i<d;i++){a[d+i]=a[i]^b;seen|=1ull<<a[d+i];}
 }
 return a;
}
bool equiv(const Rep &a,U S,const K&key){
 W map{};
 auto rec=[&](auto&& self,int n,U seen)->bool{
  if(n==N)return true;
  for(U Q=S&~seen;Q;Q&=Q-1){
   int j=countr_zero(Q);
   if(key[j]!=a.key[a.basis[n]])continue;
   const int b=j^map[0];
   U add=0;bool ok=true;
   for(int i=0;i<n;i++){
    int x=map[i]^b,y=a.basis[n+i];
    bool one=S>>x&1;
    if(one!=(a.set>>y&1)||(one&&key[x]!=a.key[y])){ok=false;break;}
    map[n+i]=x;add|=1ull<<x;
   }
   if(ok&&self(self,2*n,seen|add))return true;
  }
  return false;
 };
 for(U Q=S;Q;Q&=Q-1){
  map[0]=countr_zero(Q);
  if(key[map[0]]==a.key[a.basis[0]]&&rec(rec,1,1ull<<map[0]))return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==2);
 N=atoi(argv[1]);assert(N==8||N==16||N==32||N==64);
 for(int a=1;a<N;a++)for(int x=0;x<N;x++)if(popcount(unsigned(a&x))&1)hyper[a-1]|=1ull<<x;
 map<vector<U>,vector<Rep>> all;
 long long n=0,reps=0,comp=0;
 for(U S,s;cin>>S;){
  assert(cin>>s&&s==0&&0<popcount(S)&&popcount(S)<=20);
  int size=popcount(S);
  auto K=pointkeys(S);
  vector<U> sig;sig.reserve(N+size);
  sig.push_back(size);
  for(int i=0;i<N-1;i++){
   int v=popcount(S&hyper[i]);sig.push_back(min(v,size-v));
  }
  sort(sig.begin()+1,sig.end());
  for(U Q=S;Q;Q&=Q-1)sig.push_back(K[countr_zero(Q)]);
  sort(sig.begin()+N,sig.end());
  auto &bank=all[sig];bool found=false;
  for(auto& a:bank){comp++;if(equiv(a,S,K)){found=true;break;}}
  if(!found){bank.push_back({S,order(S,K),K});reps++;}
  n++;
 }
 for(auto&[s,B]:all)for(auto&r:B)cout<<r.set<<" 0\n";
 cerr<<"shapes "<<n<<" exact comparisons "<<comp<<" classes "<<reps<<'\n';
}
