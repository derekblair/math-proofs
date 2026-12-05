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
 assert(argc==1);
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
 map<pair<F,int>,Column> cache;
 auto column=[&](F M,int mode)->Column&{
  auto key=pair{M,mode};
  if(cache.count(key))return cache[key];
  Column& C=cache[key];
  for(int i=0;i<4;i++)C.pref[i].resize(1<<(5*i));
  F a{};
  function<void(int)> f=[&](int i){
   if(i<4){
    const auto& list=(mode&16? ((mode>>i&1)?twoTerm:tight) : ((mode>>i&1)?extra:normal))[M[i]];
    for(int x:list){a[i]=x;f(i+1);if(x){a[i]=-x;f(i+1);}}
    return;
   }
   F b=a;fw(b);
   for(int& x:b){if(x%4)return;x=x/4+base;assert(0<=x&&x<num);}
   int k=0;
   for(int i=0;i<4;i++){C.pref[i][k]|=1u<<b[i];k=(k<<5)|b[i];}
  };
  f(0);return C;
 };
 map<unsigned,Bank> banks;
 auto bank=[&](unsigned mask)->Bank&{
  if(banks.count(mask))return banks[mask];
  Bank& D=banks[mask];
  R a{};
  function<void(int)> f=[&](int i){
   if(i<16){
    if(mask>>i&1)for(int y:{0,1,-1}){a[i]=y;f(i+1);}
    else f(i+1);
    return;
   }
   R q=a;fw(q);for(int& x:q)x=(x+64)%3-1;fw(q);
   R mn=q;
   for(int z=0;z<16;z++)for(int s:{1,-1}){
    R b=q;for(int t=0;t<16;t++)b[t]*=s*chi(z,t);
    mn=min(mn,b);
   }
   Word W{};for(int i=0;i<16;i++){assert(-16<=q[i]&&q[i]<=16);W[i]=q[i];}
   if(q==mn)D.leads.push_back(D.words.size());
   D.words.push_back(W);
  };
  f(0);
  for(auto& x:D.index)for(auto& y:x)y.resize((D.words.size()+63)/64);
  for(size_t i=0;i<D.words.size();i++)for(int x=0;x<16;x++){
   int y=D.words[i][x]+base;
   if(y<num)D.index[x][y][i/64]|=1ull<<(i%64);
  }
  return D;
 };
 array<F,16> Y{};
 int root=0,joined=0;
 while(cin>>Y[0][0]){
  for(int i=1;i<64;i++)cin>>Y[i/4][i%4];
  root++;
  unsigned omega=0;
  vector<int> X;
  for(int x=0;x<16;x++){
   if((Y[x][0]+8)%3)omega|=1u<<x;
   else for(int j=0;j<4;j++)if(!extra[Y[x][j]].empty())X.push_back(4*x+j);
  }
  vector<array<int,3>> modes{{-1,-1,-1}};
  for(int a:X)modes.push_back({a,-1,-1});
  for(int a:X)for(int b:X)if(a<b){
   modes.push_back({a,b,-1});
   if(!twoTerm[Y[a/4][a%4]].empty()&&!twoTerm[Y[b/4][b%4]].empty())
    for(int c:X)if(b<c&&!twoTerm[Y[c/4][c%4]].empty())modes.push_back({a,b,c});
  }
  set<Profile> rows;
  U visited=0,signrows=0;
  for(auto [p,q,r]:modes){
   unsigned mask=omega;array<int,16>E{};
   for(int a:{p,q,r})if(a>=0){mask|=1u<<(a/4);E[a/4]|=1u<<(a%4);}
   auto &B=bank(mask);
   array<Column*,16>P{};
   for(int x=0;x<16;x++)P[x]=&column(Y[x],E[x]);
   array<const Word*,4>S{};
   F W{};
   function<void(int)> rec=[&](int k){
    if(k==4){
     int energy=0,cost=0;
     Profile R{};
     for(int x=0;x<16;x++){
      for(int j=0;j<4;j++)W[j]=(*S[j])[x];
      fw(W);
      for(int j=0;j<4;j++){
       int y=abs(W[j]);energy+=y*y;cost+=price.at({Y[x][j],y});R[4*x+j]=y;
      }
     }
     if(energy%128==0&&cost<=10){rows.insert(R);signrows++;}
     return;
    }
    array<unsigned,16>A{};
    for(int x=0;x<16;x++){
     int key=0;
     for(int j=0;j<k;j++)key=(key<<5)|((*S[j])[x]+base);
     A[x]=P[x]->pref[k][key];
     if(!A[x])return;
    }
    if(!k){
     for(int i:B.leads){
      bool ok=true;
      for(int x=0;x<16;x++){int v=B.words[i][x]+base;if(v>=num||!(A[x]>>v&1)){ok=false;break;}}
      if(ok){S[0]=&B.words[i];rec(1);}
     }
     return;
    }
    array<int,16> order{};
    for(int x=0;x<16;x++)order[x]=x;
    sort(order.begin(),order.end(),[&](int x,int y){return popcount(A[x])<popcount(A[y]);});
    size_t N=(B.words.size()+63)/64;
    for(size_t i=0;i<N;i++){
     U Q=~0ull;
     for(int x:order){
      U R=0;
      for(unsigned v=A[x];v;v&=v-1)R|=B.index[x][countr_zero(v)][i];
      Q&=R;if(!Q)break;
     }
     for(;Q;Q&=Q-1){
      size_t u=i*64+countr_zero(Q);
      S[k]=&B.words[u];visited++;rec(k+1);
     }
    }
   };
   rec(0);
  }
  assert(root==1);
  cerr<<"root "<<root<<" modes "<<modes.size()<<" prefixes "<<visited<<" signrows "<<signrows<<" unique "<<rows.size()<<"\n";
  assert(rows.size()==90624);
  map<array<int,4>,uint64_t> hist;
  for(auto R:rows){
   int c=0,e=0,z=0,n=0;
   for(int x=0;x<64;x++){
    int y=Y[x/4][x%4],u=R[x];n+=u*u;
    c+=(y==-8&&u%3!=0);
    e+=((y==-2||y==-14)&&u%3!=0);
    z+=((y==-6||y==-10)&&u==0);
   }
   assert(n%128==0);
   hist[{c,e,z,n/64}]++;
  }
  const map<array<int,4>,uint64_t> expected{
   {{2,0,3,36},6144},{{2,0,6,42},1536},{{2,1,2,32},24576},
   {{2,1,2,38},15360},{{2,1,3,34},9216},{{2,1,3,40},24576},{{2,1,4,30},9216}};
  assert(hist==expected);
  for(auto [q,n]:hist){for(int a:q)cout<<a<<' ';cout<<n<<'\n';}
 }
}
