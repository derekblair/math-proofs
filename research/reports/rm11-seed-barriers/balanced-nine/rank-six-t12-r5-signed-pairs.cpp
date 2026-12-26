#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using R=array<int,32>;
using P=array<int,4>;
using Mag=array<uint8_t,64>;
using Word=array<int8_t,32>;
constexpr int base=16;
template<size_t n> void fw(array<int,n>& a){
 for(unsigned b=1;b<n;b*=2)for(unsigned i=0;i<n;i++)if(!(i&b)){
  int x=a[i],y=a[i^b];a[i]=x+y;a[i^b]=x-y;
 }
}
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))%2);}
int main(int argc,char**argv){
 assert(argc==3);
 int budget=atoi(argv[1]),weight=atoi(argv[2]);
 assert(budget==0||budget==2||budget==4||budget==6||budget==8);
 map<int,set<int>> tight,normal,extra,two;
 map<pair<int,int>,int> price;
 map<pair<int,array<int,3>>,unsigned> local;
 for(int s=0;s<256;s++){
  P v{};int m=0;for(int i=0;i<4;i++){int a=s>>(2*i)&3;v[i]=8*a-14;m+=a==1||a==2;}
  int y=(v[0]+v[1]+v[2]+v[3])/4;bool nz=(y+8)%3!=0;
  assert(m>=int(nz));fw(v);
  array<int,3> m3{};
  for(int j=1;j<4;j++){
   assert(v[j]%8==0);int x=abs(v[j])/4;m3[j-1]=x;
   if(m==int(nz))tight[y].insert(x);
   if(nz||x%3==0)normal[y].insert(x);else {extra[y].insert(x);if(m==2)two[y].insert(x);}
   auto k=pair{y,x};if(!price.count(k)||price[k]>m-int(nz))price[k]=m-int(nz);
  }
  sort(m3.begin(),m3.end());local[{y,m3}]|=1u<<(m-int(nz));
 }
 assert((tight[-8]==set<int>{6})&&(extra[-2]==set<int>{4,8}));
 array<int,64> Y{};
 int roots=0,matched=0;
 while(cin>>Y[0]){
  for(int i=1;i<64;i++)cin>>Y[i];
  ++roots;
  vector<int> tags{-1};
  unsigned omega=0;
  for(int i=0;i<32;i++){
   bool active=(Y[2*i]+8)%3!=0;assert(active==((Y[2*i+1]+8)%3!=0));
   if(active)omega|=1u<<i;
   else if(budget>=4)for(int j=0;j<2;j++)if(!extra[Y[2*i+j]].empty())tags.push_back(2*i+j);
  }
  set<Mag> all;
  map<unsigned,vector<pair<int,int>>> modes;
  modes[omega].emplace_back(-1,-1);
  for(int a:tags)if(a>=0){
   modes[omega|(1u<<(a/2))].emplace_back(a,-1);
   for(int b:tags)if((weight>=0||budget>=6)&&b>a&&(budget>4||(!two[Y[a]].empty()&&!two[Y[b]].empty())))
    modes[omega|(1u<<(a/2))|(1u<<(b/2))].emplace_back(a,b);
  }
  for(const auto& [mask,modes1]:modes){
   vector<Word> pool;vector<bool> norm;
   R f{};
   function<void(int)> gen=[&](int j){
    if(j<32){
     if(mask>>j&1)for(int v:{0,1,-1}){f[j]=v;gen(j+1);}
     else gen(j+1);
     return;
    }
    R W=f;fw(W);for(int& x:W)x=(x+64)%3-1;fw(W);
    Word q{};for(int i=0;i<32;i++){if(abs(W[i])>12)return;q[i]=W[i];}
    bool least=true;
    for(int a=0;a<32&&least;a++)for(int s:{1,-1}){
     for(int j=0;j<32;j++){
      int v=s*chi(a,j)*q[j];
      if(v==q[j])continue;
      if(v<q[j])least=false;
      break;
     }
     if(!least)break;
    }
    pool.push_back(q);norm.push_back(least);
   };
   gen(0);
  for(auto [tag,tag2]:modes1){
   array<array<unsigned,32>,32>M{};
   array<unsigned,32>L{},B{};
   for(int x=0;x<32;x++){
    auto menu=[&](int j)->const set<int>&{int f=2*x+j,y=Y[f];
      if(tag2>=0&&budget==4)return (f==tag||f==tag2)?two[y]:tight[y];
      return (f==tag||f==tag2)?extra[y]:budget?normal[y]:tight[y];};
    for(int a:menu(0))for(int b:menu(1))for(int s:{1,-1})for(int t:{1,-1}){
     assert((a-b)%2==0);
     int z=(s*a+t*b)/2+base,w=(s*a-t*b)/2+base;
     L[x]|=1u<<z;B[x]|=1u<<w;M[x][z]|=1u<<w;
    }
   }
   vector<Word> words;
   vector<size_t> lead;
   for(size_t j=0;j<pool.size();j++){
    auto &W=pool[j];bool l=true,r=true;
    for(int i=0;i<32;i++){
     l&=(L[i]>>(W[i]+base))&1;
     r&=(B[i]>>(W[i]+base))&1;
     if(!l&&!r)break;
    }
    assert(l==r);
    if(!l)continue;
    if(norm[j])lead.push_back(words.size());
    words.push_back(W);
   }
   const size_t n=(words.size()+63)/64;
   array<array<vector<U>,32>,32> bits{};
   for(auto& x:bits)for(auto& y:x)y.resize(n);
   for(size_t k=0;k<words.size();k++)for(int x=0;x<32;x++)
    bits[x][words[k][x]+base][k/64]|=1ull<<(k%64);
   for(size_t a:lead){
    const auto& A=words[a];array<int,32> order{};
    for(int i=0;i<32;i++)order[i]=i;
    sort(order.begin(),order.end(),[&](int x,int y){
     return popcount(M[x][A[x]+base])<popcount(M[y][A[y]+base]);
    });
    for(size_t i=0;i<n;i++){
     U q=~0ull;
     for(int x:order){
      U X=0;for(unsigned b=M[x][A[x]+base];b;b&=b-1)X|=bits[x][countr_zero(b)][i];
      q&=X;if(!q)break;
     }
     for(;q;q&=q-1){
      const auto& B=words[i*64+countr_zero(q)];
      Mag P{};int energy=0,cost=0;
      for(int x=0;x<32;x++){
       int a=abs(A[x]+B[x]),b=abs(A[x]-B[x]);
       P[2*x]=a;P[2*x+1]=b;
       energy+=a*a+b*b;
       cost+=price.at({Y[2*x],a})+price.at({Y[2*x+1],b});
      }
      if(energy%128==0&&cost<=budget)all.insert(P);
     }
    }
   }
  }
  }
  cerr<<"root "<<roots<<" tags "<<tags.size()<<" vectors "<<all.size()<<endl;
  if(weight<0){cout<<"root "<<roots<<" row "<<!all.empty()<<endl;matched+=!all.empty();continue;}
  vector<Mag>D(all.begin(),all.end());vector<int>E;
  for(auto A:D){int n=0;for(int x:A)n+=x*x;E.push_back(n/64);}
  auto has=[&](int x,int a,int b,int c){
   array<int,3>P{a,b,c};sort(P.begin(),P.end());auto it=local.find({Y[x],P});
   return it==local.end()?0u:it->second;
  };
  bool have=false;
  for(int j=0;j<(int)D.size()&&!have;j++)for(int i=0;i<=j&&!have;i++){
   bool ok=true;
   for(int x=0;x<64&&ok;x++){
    ok=false;
    for(int a=0;a<=12;a+=2)if(has(x,D[i][x],D[j][x],a)){ok=true;break;}
   }
   if(!ok)continue;
   for(int k=j;k<(int)D.size();k++)if(E[i]+E[j]+E[k]==weight){
    unsigned dp=1;
    for(int x=0;x<64&&dp;x++){
     unsigned R=0,m=has(x,D[i][x],D[j][x],D[k][x]);
     for(;m;m&=m-1)R|=dp<<countr_zero(m);
     dp=R&((2u<<budget)-1);
    }
    if(dp&(1u<<budget)){have=true;break;}
   }
  }
  matched+=have;
  cout<<"root "<<roots<<" joined "<<have<<endl;
 }
 
 cout<<"joined "<<matched<<"/"<<roots<<endl;
}
