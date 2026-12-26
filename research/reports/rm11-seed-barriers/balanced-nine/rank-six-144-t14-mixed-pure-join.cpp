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
 assert(argc==3||argc==4);int budget=atoi(argv[1]),wgt=atoi(argv[2]);
 const int max_tags=argc==4?atoi(argv[3]):2;
 assert(0<=max_tags&&max_tags<=5&&0<=budget&&budget<=16);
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
   for(int j=0;j<4;j++){
    if((Y[x][j]+8)%3)omega|=1u<<x;
    else if(!extra[Y[x][j]].empty())X.push_back(4*x+j);
   }
  }
  U purePlane=0;
  for(int i=1;i<64;i++)for(int p:{0,1}){
   U L=0;bool ok=true;
   for(int x=0;x<64;x++)if((popcount(unsigned(x&i))&1)==p){
    L|=1ull<<x;
    ok&=(Y[x/4][x%4]==-8||Y[x/4][x%4]==4);
   }
   if(ok){assert(!purePlane);purePlane=L;}
  }
  assert(popcount(purePlane)==32);
  vector<vector<int>> modes;
  vector<int> tag;
  function<void(int,int)> tags=[&](int i,int spent){
   int a=0;for(int x:tag)a+=purePlane>>x&1;
   int other=tag.size()-a;
   if(a+2*other+4>budget)return;
   if(a>=2&&a%2==0)modes.push_back(tag);
   if(tag.size()==size_t(max_tags))return;
   for(;i<(int)X.size();i++){
    auto a=X[i];int low=100;
    for(int v:extra[Y[a/4][a%4]])low=min(low,price.at({Y[a/4][a%4],v}));
    if(spent+low<=budget){tag.push_back(a);tags(i+1,spent+low);tag.pop_back();}
   }
  };
  tags(0,0);
  set<Profile> rows;
  U visited=0,signrows=0;
  for(auto &tag:modes){
   unsigned mask=omega;array<int,16>E{};
   for(int a:tag){mask|=1u<<(a/4);E[a/4]|=1u<<(a%4);}
   auto &B=bank(mask);
   array<Column*,16>P{};
   for(int x=0;x<16;x++)P[x]=&column(Y[x],E[x]+(((tag.size()*2==size_t(budget))||!budget)?16:0));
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
     if(energy%128==0&&cost<=budget){rows.insert(R);signrows++;}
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
  cerr<<"root "<<root<<" modes "<<modes.size()<<" prefixes "<<visited<<" signrows "<<signrows<<" unique "<<rows.size()<<"\n";
  if(wgt==-2||wgt==-4){
   map<array<int,5>,int> histogram;
   for(auto R:rows){
    int a=0,b=0,inside6=0,ten=0,de=0;
    for(int i=0;i<64;i++){
     if((Y[i/4][i%4]+8)%3){inside6+=R[i]==6;ten+=R[i]==10;}
     else if(R[i]%3){if(i>=32)a++;else b++;}
     de+=R[i]*R[i];
    }
    histogram[{a,b,inside6,ten,de/64}]++;
   }
   for(auto [p,n]:histogram){for(int q:p)cout<<q<<' ';cout<<n<<'\n';}
  }
  if(wgt<0){joined+=!rows.empty();cout<<"root "<<root<<" row "<<!rows.empty()<<endl;continue;}
  vector<Profile>D(rows.begin(),rows.end());
  vector<int> E;
  for(auto A:D){int n=0;for(int u:A)n+=u*u;assert(n%128==0);E.push_back(n/64);}
  auto local=[&](int x,int a,int b,int c){
   array<int,3>S{a,b,c};sort(S.begin(),S.end());auto k=prices.find({Y[x/4][x%4],S});
   return k==prices.end()?0u:k->second;
  };
  // At mean -8 the only valid sorted menus are (6,6,6), (2,2,6),
  // (2,2,2). Therefore a sector cannot have exactly one tag and
  // the number of tags is precisely the surplus spent in that sector.
  array<bool,64> pure{};
  for(int x=0;x<64;x++)pure[x]=Y[x/4][x%4]==-8;
  vector<U> tagsByRow(D.size());
  unordered_map<U,vector<int>> rowsByTags;
  for(int i=0;i<(int)D.size();i++){
   U A=0;
   for(int x=0;x<64;x++)if(pure[x]&&D[i][x]!=6){assert(D[i][x]==2);A|=U(1)<<x;}
   tagsByRow[i]=A;rowsByTags[A].push_back(i);
  }
  vector<pair<U,vector<int>*>> groups;
  for(auto& [A,R]:rowsByTags)groups.push_back({A,&R});
  sort(groups.begin(),groups.end(),[](auto a,auto b){
   return pair{popcount(a.first),a.first}<pair{popcount(b.first),b.first};});
  bool have=false;
  U checked=0;
  for(size_t x=0;x<groups.size()&&!have;x++){
   auto [A,P]=groups[x];
   if(3*popcount(A)>budget)break;
   for(size_t y=x;y<groups.size()&&!have;y++){
    auto [B,Q]=groups[y];
    if(popcount(A)+2*popcount(B)>budget)break;
    const U forced=A^B,opt=A&B;
    for(U s=opt;;s=(s-1)&opt){
     U C=forced|s;
     if(pair{popcount(C),C}>=pair{popcount(B),B}&&popcount(A)+popcount(B)+popcount(C)<=budget){
      auto F=rowsByTags.find(C);
      if(F!=rowsByTags.end()){
       const unsigned start=1u<<(popcount(A)+popcount(B)+popcount(C));
       for(int i:*P)for(int j:*Q){
        if(A==B&&i>j)continue;
        for(int k:F->second)if((B!=C||j<=k)&&E[i]+E[j]+E[k]==wgt){
         checked++;
         unsigned mask=start;
         for(int z=0;z<64&&mask;z++)if(!pure[z]){
          unsigned R=0;
          for(unsigned p=local(z,D[i][z],D[j][z],D[k][z]);p;p&=p-1)R|=mask<<countr_zero(p);
          mask=R&((2u<<budget)-1);
         }
         if(mask&(1u<<budget)){have=true;break;}
        }
       }
      }
     }
     if(s==0||have)break;
    }
   }
  }
  cerr<<"root "<<root<<" pure-tag groups "<<groups.size()<<" weight-and-tag triples checked "<<checked<<"\n";
  joined+=have;
  cout<<"root "<<root<<" joined "<<have<<endl;
 }

 cout<<"joined "<<joined<<"/"<<root<<endl;
}
