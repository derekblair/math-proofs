#include <algorithm>
#include <unordered_map>
#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <initializer_list>
using namespace std;
constexpr int N=81, K=2401, OFF=1200, L=22;
array<array<int,4>,N> rows;
array<array<int,10>,N> dif;
array<array<uint8_t,3>,6> P{{{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}};
vector<array<int16_t,6>> sig(N*N*N);
int c3(int u,int v,int extra){int r=0,k=1;for(int i=0;i<3;i++,u/=3,v/=3,k*=3)r+=k*((u%3+v%3+extra)%3);return r;}
int idx(int a,int b,int c){return N*(N*a+b)+c;}
int h(int a,int b){return (a+3-b)%3;}
void setup(){
 for(int n=0;n<N;n++){int a=n;for(int& x:rows[n]){x=a%3;a/=3;}
  auto r=rows[n]; int b=0;
  for(int v:r)dif[n][b++]=v;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)dif[n][b++]=h(r[j],r[i]);
 }
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)for(int p=0;p<6;p++){
  int y=OFF,k=1;bool ok=true;
  for(int j=0;j<4;j++,k*=7){
   array<int,3> f{};
   f[h(P[p][0],rows[a][j])]++;f[h(P[p][1],rows[b][j])]++;f[h(P[p][2],rows[c][j])]++;
   int r=-1,m=-1;
   for(int u=0;u<3;u++){
    if(f[u]==3)ok=false;
    if(f[u]==2)r=u;
    if(!f[u])m=u;
   }
   if(!ok)break;
   if(r>=0){int x=min(r,m),w=max(r,m);y+=k*(r<m?1:-1)*(x==0?w:3);}
  }
  sig[idx(a,b,c)][p]=ok?y:-1;
 }
}
struct T {int i,j,k,p;uint32_t bits()const{return (1U<<i)|(1U<<j)|(1U<<k);}};
array<vector<T>,K> seen;
vector<int> used;
using R=array<int,L>;
uint64_t hashv=1469598103934665603ULL;
void feed(uint64_t x){hashv=(hashv^x)*1099511628211ULL;}
void literal(const R& r,initializer_list<T> a){
 array<array<int,3>,5> g{};
 uint32_t v=0;
 for(auto [i,j,k,p]:a){
  const T t{i,j,k,p};assert(!(v&t.bits()));v|=t.bits();
  const array<int,3> at{i,j,k};
  for(int b=0;b<3;b++){
    ++g[0][P[p][b]];
    for(int q=0;q<4;q++)++g[q+1][h(P[p][b],rows[r[at[b]]][q])];
  }
  feed(t.bits());feed(p);
 }
 for(auto x:g)for(int n:x)assert(n==int(a.size()));
}
int neutral(const R&r){

 // Each actual profile in one A−E bucket is the certified length-10 atlas.
 // In a neutral triple both E and A are permutations of F3. Their vector
 // of coordinatewise differences is constant or contains all three residues.
 // Since retained residues are only 1 and 2, any neutral triple sits in one
 // bucket, impossible in this atlas. The general literal engine is separate.
 for(int x:used)seen[x].clear();
 used.clear();
 for(int k=2;k<L;k++){
  for(int j=1;j<k;j++)for(int i=0;i<j;i++){
   auto &s=sig[idx(r[i],r[j],r[k])];
   for(int p=0;p<6;p++)if(s[p]>=0){
    const T t{i,j,k,p};
    for(const T &a:seen[2*OFF-s[p]])if(!(a.bits()&t.bits())){
     literal(r,{a,t});return 6;
    }
   }
  }
  for(int j=1;j<k;j++)for(int i=0;i<j;i++){
   auto &s=sig[idx(r[i],r[j],r[k])];
   for(int p=0;p<6;p++)if(s[p]>=0){
    if(seen[s[p]].empty())used.push_back(s[p]);
    seen[s[p]].push_back({i,j,k,p});
   }
  }
 }
 return 0;
}




// In a neutral six supported on A=1,2, if f(v) counts marks of
// hue v in A=1, A-balance forces f(v+1)=f(v+2) for all v.
// A single bucket cannot contain such a six by atlas irreducibility,
// so exactly one mark of each hue occurs in each bucket.
struct First {
 array<T,K> item{};
 array<bool,K> by{};
 First(const R& r,int n){
  for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
   const auto &S=sig[idx(r[i],r[j],r[k])];
   for(int p=0;p<6;p++)if(S[p]>=0&&!by[S[p]]){by[S[p]]=true;item[S[p]]={i,j,k,p};}
  }
 }
};
bool crossNeutral(const First& F,const R& r,int a,int b,uint32_t& preferred){
 for(int k=a+2;k<a+b;k++)for(int j=a+1;j<k;j++)for(int i=a;i<j;i++){
  const auto& S=sig[idx(r[i],r[j],r[k])];
  for(int p=0;p<6;p++)if(S[p]>=0&&F.by[2*OFF-S[p]]){preferred=1+uint32_t(S[p]*32768+(i-a)+((j-a)<<4)+((k-a)<<8)+(p<<12));literal(r,{F.item[2*OFF-S[p]],{i,j,k,p}});return true;}
 }
 return false;
}

using Key=array<int,9>;
uint64_t packed(const Key& x){uint64_t k=0;for(int u:x)k=k*12+u;return k;}
vector<array<int,3>> cyc(array<int,3> x){
 vector<array<int,3>> a;
 for(int i=0;i<3;i++){a.push_back(x);rotate(x.begin(),x.begin()+1,x.end());}
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;
}

int main(int argc,char**argv){
 assert(argc==11);setup();
 const int LA=stoi(argv[4]),LB=stoi(argv[5]),p=stoi(argv[6]),q=stoi(argv[7]);
 assert(8<=LA&&LA<=11&&6<=LB&&LB<=11&&0<=p&&p<=q);
 ifstream f(argv[1],ios::binary),g(argv[2],ios::binary),ks(argv[3]);assert(f&&g&&ks);
 vector<unsigned char> A((istreambuf_iterator<char>(f)),{}),B((istreambuf_iterator<char>(g)),{});
 assert(!A.empty()&&!B.empty()&&A.size()%LA==0&&B.size()%LB==0);
 vector<Key> keys;Key k{};while(ks>>k[0]){for(int i=1;i<9;i++)assert(ks>>k[i]);keys.push_back(k);}assert(q<=int(keys.size()));
 vector<uint32_t> preferred(B.size()/LB*27);
 unordered_map<uint64_t,vector<unsigned>> I;
 for(unsigned a=0;a<B.size();a+=LB){
  Key x{};for(int j=0;j<LB;j++){int z=B[a+j];assert(z<27);for(int r=0;r<3;r++){x[3*r+z%3]++;z/=3;}}
  for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){
   const int S[3]={b,c,d};Key y{};
   for(int r=0;r<3;r++)for(int v=0;v<3;v++)y[3*r+(v+S[r])%3]=x[3*r+v];
   I[packed(y)].push_back((a/LB)*27+b+3*c+9*d);
  }
 }
 const unsigned lo=stoul(argv[9]),hi=stoul(argv[10]);assert(lo<=hi&&hi<=A.size()/LA);
 for(int kid=p;kid<q;kid++){
  const auto K0=keys[kid];auto b=cyc({K0[0],K0[1],K0[2]}),c=cyc({K0[3],K0[4],K0[5]}),d=cyc({K0[6],K0[7],K0[8]});
  vector<pair<int,int>> residual;
  uint64_t n=0,witness=0;hashv=1469598103934665603ULL;
  for(unsigned i=lo;i<hi;i++){
   Key x{};R r{};
   for(int j=0;j<LA;j++){int z=A[LA*i+j];assert(z<27);r[j]=1+3*z;for(int u=0;u<3;u++){x[3*u+z%3]++;z/=3;}}
   const First F(r,LA);
   for(const auto& v:b)for(const auto& w:c)for(const auto& z:d){
    Key y{};bool ok=true;
    for(int j=0;j<9;j++){y[j]=x[j]+(j<3?v[j]:j<6?w[j-3]:z[j-6]);if(y[j]<0||y[j]>LB){ok=false;break;}}
    if(!ok)continue;
    auto it=I.find(packed(y));if(it==I.end())continue;
    for(unsigned u:it->second){
     ++n;
     uint32_t& old=preferred[u];
     if(old){
      uint32_t p=old-1; const int v=p>>15;
      if(F.by[2*OFF-v]){
       T t{LA+int(p&15),LA+int((p>>4)&15),LA+int((p>>8)&15),int((p>>12)&7)};
       for(int j:{t.i,t.j,t.k})r[j]=2+3*c3(B[LB*(u/27)+j-LA],u%27,2);
       literal(r,{F.item[2*OFF-v],t});++witness;continue;
      }
     }
     for(int j=0;j<LB;j++)r[LA+j]=2+3*c3(B[LB*(u/27)+j],u%27,2);
     if(crossNeutral(F,r,LA,LB,old))witness++;else residual.push_back({i,u});
    }
   }
  }
  const string base=string(argv[8])+"/"+to_string(kid)+"-"+to_string(lo)+"-"+to_string(hi)+".log";const string temp=base+".tmp";
  ofstream out(temp);assert(out);
  out<<"key "<<kid<<" pairs "<<n<<" six "<<witness<<" residual "<<n-witness<<" digest "<<hashv<<"\n";
  for(auto [i,u]:residual) out<<i<<" "<<u<<"\n";
  out.close();assert(out);assert(rename(temp.c_str(),base.c_str())==0);
 }
}
