#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string_view>
#include <vector>
#include <unordered_set>
#include <unordered_map>
using namespace std;
using U=uint64_t;
using R=array<int,16>;
using F=array<int,4>;
using Word=array<int8_t,16>;
using Profile=array<uint8_t,64>;
constexpr int base=16,num=32;
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))%2);}
template<size_t n>void fw(array<int,n>& a){for(unsigned b=1;b<n;b*=2)for(unsigned x=0;x<n;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
struct Bank{
 vector<Word> words;
 vector<int> leads;
 array<array<vector<U>,num>,16> index;
};
struct Column{array<vector<unsigned>,4> pref;};
int main(int argc,char**argv){
 map<int,set<int>> tight,normal,extra,twoTerm;
 map<pair<int,int>,int> price;
 map<pair<int,array<int,3>>,unsigned> prices;
 for(int s=0;s<256;s++){
  F Y{};int m=0;
  for(int j=0;j<4;j++){int z=(s>>(2*j))&3;Y[j]=8*z-14;m+=z==1||z==2;}
  int y=(Y[0]+Y[1]+Y[2]+Y[3])/4;
  bool nz=(y+8)%3!=0;
  fw(Y);array<int,3>P{};
  for(int j=1;j<4;j++){
   assert(Y[j]%8==0);
   int x=abs(Y[j])/4;
   P[j-1]=x;
   if(m==int(nz))tight[y].insert(x);
   if(nz||x%3==0)normal[y].insert(x);
   else {
    extra[y].insert(x);
    if(m==2)twoTerm[y].insert(x);
   }
   auto key=pair{y,x};
   if(!price.count(key)||price[key]>m-int(nz))price[key]=m-int(nz);
  }
  sort(P.begin(),P.end());
  assert(m>=int(nz));
  prices[{y,P}]|=1u<<(m-int(nz));
 }
 assert((tight[-8]==set<int>{6}) && (extra[-2]==set<int>{4,8}));

 array<int,64> Y{};
 for(int& y:Y)assert(cin>>y);
 int budget;assert(cin>>budget);
 U groupOrder;int nG;assert(cin>>groupOrder>>nG&&groupOrder>0&&nG>=0);
 vector<array<uint8_t,64>> G(nG);
 for(auto&g:G){
  U S=0;
  for(int i=0,k;i<64;i++){
   assert(cin>>k&&0<=k&&k<64);g[i]=k;assert(Y[i]==Y[k]);S|=1ull<<k;
  }
  assert(S==~0ull);
  for(int i=0;i<64;i++)for(int j=0;j<64;j++)assert(g[i^j]==(g[i]^g[j]^g[0]));
 }
 array<array<array<array<unsigned,7>,7>,7>,64> L{};
 U ext=0;
 for(int x=0;x<64;x++){
  if(Y[x]==-8||Y[x]==4)ext|=1ull<<x;
  for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++){
   array<int,3>S{2*a,2*b,2*c};sort(S.begin(),S.end());
   auto k=prices.find({Y[x],S});if(k!=prices.end())L[x][a][b][c]=k->second;
  }
 }
 assert(popcount(ext)==count(Y.begin(),Y.end(),-8)+count(Y.begin(),Y.end(),4));
 using Row=array<uint8_t,64>;
 using Bucket=map<U,vector<Row>>;
 map<array<int,4>,vector<Row>> bank;
 map<array<int,4>,Bucket> expanded;
 int nP;assert(cin>>nP&&nP>0);
 for(int i=0;i<nP;i++){
  array<int,4> v{};
  for(int& x:v)assert(cin>>x);
  int n;assert(cin>>n&&n>=0);
  auto& A=bank[v];
  for(int j=0;j<n;j++){
   string s;assert(cin>>s&&s.size()==64);
   Row r{};
   int e=0,f=0,w=0;
   for(int x=0;x<64;x++){
    int a=s[x]<='9'?s[x]-'0':s[x]-'a'+10;
    assert(0<=a&&a<=12&&a%2==0);
    r[x]=a/2;
    if(ext>>x&1){assert(a==2||a==6);e+=a==2;}
    else if((Y[x]+8)%3==0)f+=a%3!=0;
    w+=a*a;
   }
   assert(w%64==0&&v[0]==e&&v[1]==f&&v[3]==w/64);
   A.push_back(r);
  }
 }
 auto mask=[&](const Row& x){
  U a=0;for(U s=ext;s;s&=s-1)if(x[countr_zero(s)]==1)a|=s&-s;return a;
 };
 auto expand=[&](array<int,4> v)->Bucket&{
  auto[k,fresh]=expanded.try_emplace(v);
  if(!fresh)return k->second;
  struct Hash{size_t operator()(const Row&r)const{
   U v=0x9e3779b97f4a7c15ull;
   for(int i=0;i<64;i+=8){U a=0;for(int j=0;j<8;j++)a|=U(r[i+j])<<(j*8);v^=a+0x9e3779b97f4a7c15ull+(v<<6)+(v>>2);}
   return v;
  }};
  unordered_set<Row,Hash> seen;vector<Row> Q;
  for(const auto&r:bank.at(v))if(seen.insert(r).second)Q.push_back(r);
  for(size_t i=0;i<Q.size();i++){
   Row r=Q[i];
   for(const auto&g:G){
    Row t{};for(int i=0;i<64;i++)t[g[i]]=r[i];
    if(seen.insert(t).second)Q.push_back(t);
   }
  }
  for(const auto&r:Q)k->second[mask(r)].push_back(r);
  cerr<<"expand ";for(int x:v)cerr<<x<<' ';cerr<<seen.size()<<" rows, "<<k->second.size()<<" buckets\n";
  return k->second;
 };
 int nT;assert(cin>>nT&&nT>0);
 for(int i=0;i<nT;i++){
  array<array<int,4>,3>T{};
  for(auto&z:T)for(int& x:z)assert(cin>>x);
  // Any solution may move its first row to the atlas using an
  // automorphism of this same mean profile. Only the other two
  // rows need to be expanded into the original coordinates.
  sort(T.begin(),T.end(),[&](auto a,auto b){return bank.at(a).size()<bank.at(b).size();});
  const auto&A=bank.at(T[0]);
  auto&B=expand(T[1]);auto&C=expand(T[2]);
  U tests=0,match=0,tagmatch=0;
  const unsigned full=(2u<<budget)-1;
  for(auto&a:A){
   U ma=mask(a);
   for(const auto&[mb,V]:B){
    U opt=ma&mb,must=ma^mb;
    int slack=T[2][0]-popcount(must);
    if(slack<0||slack>popcount(opt))continue;
    for(U z=opt;;z=(z-1)&opt){
     if(popcount(z)==slack){
      U mc=must|z;
      auto k=C.find(mc);
      if(k!=C.end()){
       tagmatch++;
       unsigned start=1u<<(T[0][0]+T[1][0]+T[2][0]);assert(start<=full);
       for(const auto&b:V)for(const auto&c:k->second){
        unsigned r=start;++tests;
        for(U v=~ext;v&&r;v&=v-1){
         int x=countr_zero(v);unsigned p=L[x][a[x]][b[x]][c[x]],t=0;
         for(;p;p&=p-1)t|=r<<countr_zero(p);
         r=t&full;
        }
        if(r>>budget&1)++match;
       }
      }
     }
     if(!z)break;
    }
   }
  }
  cout<<i<<" representatives "<<A.size()<<" tag-matches "<<tagmatch<<" tests "<<tests<<" survivors "<<match<<endl;
 }
}
