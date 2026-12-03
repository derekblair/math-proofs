#include <cstdint>
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
#include <map>
#include <set>
using namespace std;
using A=array<int,8>;
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))%2);}
void fw(A&a){for(int b=1;b<8;b*=2)for(int x=0;x<8;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
int main(){
 const unsigned D=1u|4u|16u|256u|65536u|(1u<<30);
 const unsigned O=0x55555555u^D;
 assert(popcount(D)==6&&popcount(O)==10);
 set<unsigned> banks;
 for(int a=1;a<32;a++)for(int b=a+1;b<32;b++)if(b!=(a^b))
 for(int c=b+1;c<32;c++)if(c!=(a^b)){
   unsigned T=0;
   for(int x=0;x<8;x++)T|=1u<<((x&1?a:0)^(x&2?b:0)^(x&4?c:0));
   assert(popcount(T)==8);
   banks.insert(T);
 }
 assert(banks.size()==155);
 // Cache local exact integer spectra by mask on an 8-point coset.
 map<pair<unsigned,unsigned>,vector<A>> cache;
 uint64_t cand=0,full=0;
 map<array<int,3>,uint64_t> survive;
 for(auto T:banks){
  array<int,8> sub{};
  int r=0;
  for(int a=1;a<32;a++)if((T>>a&1)&&find(sub.begin(),sub.begin()+(1<<r),a)==sub.begin()+(1<<r)){
   for(int i=0;i<(1<<r);i++)sub[i^(1<<r)]=sub[i]^a;
   ++r;
  }
  assert(r==3);
  int p=countr_zero(~T);int q=0;
  for(int x=1;x<32;x++)if(!(T>>x&1)&&!(T>>(x^p)&1)){q=x;break;}
  assert(q);
  array<vector<A>*,4> L{};
  for(int j=0;j<4;j++){
   int x=(j&1?p:0)^(j&2?q:0);
   unsigned o=0,d=0;
   for(int i=0;i<8;i++){
    if(O>>(x^sub[i])&1)o|=1u<<i;
    if(D>>(x^sub[i])&1)d|=1u<<i;
   }
   const auto K=pair{o,d};
   if(!cache.count(K)){
    auto& Q=cache[K];
    A a{};
    function<void(int)> f=[&](int i){
     if(i==8){A w=a;fw(w);if(abs(w[0])<=5)Q.push_back(w);return;}
     if(d>>i&1){a[i]=0;f(i+1);}
     else if(o>>i&1){for(int v:{-1,1}){a[i]=v;f(i+1);}}
     else{for(int v:{-2,0,2}){a[i]=v;f(i+1);}}
    };
    f(0);
   }
   L[j]=&cache[K];
  }
  set<array<int,4>> zero;
  for(int pos=0;pos<4;pos++)for(int signs=0;signs<16;signs++){
   array<int,4> z{};
   for(int i=0;i<4;i++){for(int j=0;j<4;j++)z[i]+=(j==pos?2:6)*chi(i,j)*(signs>>j&1?-1:1);assert(z[i]%4==0);z[i]/=4;}
   zero.insert(z);
  }
  for(int a=1;a<8;a++)for(int b=a+1;b<8;b++){
   array<map<array<int,3>,vector<const A*>>,4> V;
   for(int i=0;i<4;i++)for(auto& w:*L[i]){
    auto k=array<int,3>{abs(w[0]),abs(w[a]),abs(w[b])};
    if(!(k[1]==0||k[1]==3||k[1]==6)||!(k[2]==0||k[2]==3||k[2]==6))continue;
    int n=0;bool ok=true;
    for(int j=1;j<8;j++)if(j!=a&&j!=b){
     if(abs(w[j])>4){ok=false;break;}
     n+=abs(w[j])>=3;
    }
    if(ok&&n<=1)V[i][{w[0],k[1],k[2]}].push_back(&w);
   }
   for(auto s:zero)for(int t=-1;t<4;t++)for(int u=-1;u<4;u++){
    array<vector<const A*>*,4> Q{};
    bool ok=true;
    for(int j=0;j<4;j++){
     auto mag=[&](int x){return x<0?3:x==j?6:0;};
     auto it=V[j].find({s[j],mag(t),mag(u)});
     if(it==V[j].end()){ok=false;break;}
     Q[j]=&it->second;
    }
    if(!ok)continue;
    for(auto A0:*Q[0])for(auto A1:*Q[1])for(auto A2:*Q[2])for(auto A3:*Q[3]){
     ++cand;
     auto check=[&](int k){return ((*A0)[k]*(*A1)[k]*(*A2)[k]*(*A3)[k])<0;};
     if((t<0&&!check(a))||(u<0&&!check(b)))continue;
     ++full;
     int f=0,g=0;
     bool good=true;
     for(int k=1;k<8&&good;k++)if(k!=a&&k!=b){
      int x=(*A0)[k],y=(*A1)[k],z=(*A2)[k],w=(*A3)[k];
      for(int v:{x+y+z+w,x-y+z-w,x+y-z-w,x-y-z+w}){
       int q=abs(v);
       if(q!=2&&q!=10){good=false;break;}
       f+=q==6;g+=q==10;
      }
     }
     if(good&&g==1){
      survive[{f,g,25+(f+3*g)/2}]++;
     }
    }
   }
  }
 }
 cout<<"candidates "<<cand<<" signed "<<full<<endl;
 for(auto [a,n]:survive)cout<<a[0]<<' '<<a[1]<<' '<<a[2]<<' '<<n<<endl;
}
