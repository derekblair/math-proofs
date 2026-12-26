#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <set>
using namespace std;
using U=uint64_t;
using R=array<int,8>;
using W=array<int8_t,8>;
using C=array<unordered_map<U,unsigned>,8>;
constexpr int base=8,nb=17;
int chi(int a,int b){return 1-2*(popcount(unsigned(a&b))&1);}
void fw(R&a){for(int d=1;d<8;d*=2)for(int j=0;j<8;j++)if(!(j&d)){
 int x=a[j],y=a[j|d];a[j]=x+y;a[j|d]=x-y;
}}
struct Bank{vector<W> word;vector<int> lead;array<array<vector<U>,nb>,8> index;};
int main(int argc,char**argv){
 assert(argc==2);int budget=atoi(argv[1]);
 map<int,C> cols;
 auto column=[&](int mode)->C&{
  auto [it,fresh]=cols.try_emplace(mode);
  auto& M=it->second;
  if(!fresh)return M;
  R A{};
  auto go=[&](auto&& self,int j)->void{
   if(j==8){
    R x=A;fw(x);
    for(int& v:x){if(v%8)return;v=v/8+base;if(v<0||v>=nb)return;}
    U k=0;for(int j=0;j<8;j++){M[j][k]|=1u<<x[j];k=(k<<5)|x[j];}
    return;
   }
   for(int m:{-10,-6,-2,2,6,10}){
    if(mode>=0&&abs(m)!=((mode>>j&1)?2:6))continue;
    A[j]=m;self(self,j+1);
   }
  };
  go(go,0);return M;
 };
 map<unsigned,Bank> banks;
 auto words=[&](unsigned mask)->Bank&{
  auto [it,fresh]=banks.try_emplace(mask);
  auto &B=it->second;
  if(!fresh)return B;
  R x{};
  auto go=[&](auto&& self,int j)->void{
   if(j==8){
    auto y=x;fw(y);for(int& x:y)x=(x+10)%3-1;fw(y);
    W a{};for(int j=0;j<8;j++)a[j]=y[j];
    bool least=true;
    for(int k=0;k<8&&least;k++)for(int s:{1,-1}){
     for(int j=0;j<8;j++)if(int v=s*chi(k,j)*a[j];v!=a[j]){if(v<a[j])least=false;break;}
     if(!least)break;
    }
    if(least)B.lead.push_back(B.word.size());
    B.word.push_back(a);return;
   }
   for(int z:{0,1,-1})if(!z||(mask>>j&1)){x[j]=z;self(self,j+1);}
  };
  go(go,0);
  unsigned N=(B.word.size()+63)/64;
  for(auto &z:B.index)for(auto &q:z)q.resize(N);
  for(unsigned i=0;i<B.word.size();i++)for(int j=0;j<8;j++)B.index[j][B.word[i][j]+base][i/64]|=1ull<<(i%64);
  return B;
 };
 map<array<int,4>,U> tally;
 U rows=0,prefix=0;
 int tags=0;
 for(int t;cin>>t;){
  array<int,8> T{};
  for(int j=0;j<64;j++){
   if(j)cin>>t;
   if(j<8)assert(t==0);
   else {assert(t==-8||t==12);if(t==12)T[j/8]|=1u<<(j%8);}
  }
  C* col[8];unsigned mask=1;int e=0;
  col[0]=&column(-1);
  for(int j=1;j<8;j++){col[j]=&column(T[j]);if(T[j])mask|=1u<<j;e+=popcount(unsigned(T[j]));}
  auto &B=words(mask);
  array<const W*,8>S{};
  auto gen=[&](auto&& self,int k)->void{
   if(k==8){
    R q{};for(int j=0;j<8;j++)q[j]=(*S[j])[0];fw(q);
    int f=0,t=0;for(int x:q){f+=abs(x)==6;t+=abs(x)==10;}
    int v2=64+3*t+f-e;
    if(v2%4==0&&e+f<=budget){
     tally[{e,f,t,v2/2}]++;rows++;
     cerr<<"row "<<tags<<' '<<e<<' '<<f<<' '<<t<<' ';
     for(int x:q)cerr<<abs(x)<<' ';
     U p=0,occ=0;
     R g{};
     for(int x=0;x<8;x++){
      for(int j=0;j<8;j++)g[j]=(*S[j])[x];
      fw(g);
      for(int j=0;j<8;j++){
       assert((g[j]-2)%4==0);
       if(((g[j]-2)/4)&1)p|=1ull<<(8*x+j);
      }
     }
     for(int sx=0;sx<8;sx++)for(int sy=0;sy<8;sy++){
      int h=0;
      for(int a=0;a<8;a++)h+=chi(a,sx)*(*S[sy])[a];
      assert(h%8==0&&abs(h)<=8);
      if(h)occ|=1ull<<(8*sx+sy);
     }
     assert(popcount(occ)==v2/2);
     auto bit=[&](int a){return int(p>>a&1);};
     int pair[6][6]{};
     for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)
      for(U X=occ;X;X&=X-1)if((countr_zero(X)>>i&1)&&(countr_zero(X)>>j&1))pair[i][j]^=1;
     for(int a=0;a<64;a++){
      int pred=bit(0);
      for(int i=0;i<6;i++)if(a>>i&1){
       pred^=bit(1<<i)^bit(0);
       for(int j=i+1;j<6;j++)if(a>>j&1)pred^=pair[i][j];
      }
      assert(pred==bit(a));
     }
     cerr<<p<<' '<<occ;
     cerr<<'\n';
    }
    return;
   }
   array<unsigned,8>A{};
   for(int j=0;j<8;j++){
    U z=0;for(int i=0;i<k;i++)z=(z<<5)|((*S[i])[j]+base);
    auto t=col[j]->at(k).find(z);
    if(t==col[j]->at(k).end())return;
    A[j]=t->second;
   }
   if(k==0){
    for(int u:B.lead){
     auto&Z=B.word[u];
     bool ok=true;for(int j=0;j<8;j++)if(!(A[j]>>(Z[j]+base)&1)){ok=false;break;}
     if(ok){S[0]=&Z;self(self,1);}
    }
    return;
   }
   array<int,8> p{};for(int j=0;j<8;j++)p[j]=j;
   sort(p.begin(),p.end(),[&](int x,int y){return popcount(A[x])<popcount(A[y]);});
   unsigned n=(B.word.size()+63)/64;
   for(unsigned i=0;i<n;i++){
    U v=~0ull;
    for(int j:p){
     U z=0;for(unsigned x=A[j];x;x&=x-1)z|=B.index[j][countr_zero(x)][i];
     v&=z;if(!v)break;
    }
    for(;v;v&=v-1){S[k]=&B.word[64*i+countr_zero(v)];prefix++;self(self,k+1);}
   }
  };
  gen(gen,0);tags++;
 }
 cerr<<tags<<" tag orbits, "<<prefix<<" prefixes, "<<rows<<" rows\n";
 for(auto [p,n]:tally){for(int z:p)cout<<z<<' ';cout<<n<<'\n';}
}
