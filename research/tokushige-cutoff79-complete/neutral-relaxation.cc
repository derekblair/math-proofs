#include <algorithm>
#include <unordered_map>
#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
using namespace std;
constexpr int N=81, K=2401, OFF=1200, L=20;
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
void literal(const R& r,const vector<T>& a){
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



using Key=array<int,9>;
uint64_t packed(const Key& x){uint64_t k=0;for(int u:x)k=k*11+u;return k;}
vector<array<int,3>> cyc(array<int,3> x){
 vector<array<int,3>> a;
 for(int i=0;i<3;i++){a.push_back(x);rotate(x.begin(),x.begin()+1,x.end());}
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;
}
int main(int argc,char**argv){
 setup();
 ifstream f(argv[1],ios::binary),ks(argv[2]);assert(f&&ks);
 vector<unsigned char> buf((istreambuf_iterator<char>(f)),{});assert(buf.size()==423820);
 const int kid=stoi(argv[3]);Key k{};for(int x=0;x<=kid;x++)for(int j=0;j<9;j++)assert(ks>>k[j]);
 const unsigned lo=stoul(argv[4]),hi=stoul(argv[5]);assert(lo<=hi&&hi<=42382);
 vector<Key> hs;unordered_map<uint64_t,vector<unsigned>> ids;
 for(unsigned a=0;a<buf.size();a+=10){
  Key x{};for(int j=0;j<10;j++){int z=buf[a+j];assert(z<27);for(int r=0;r<3;r++){x[3*r+z%3]++;z/=3;}}
  hs.push_back(x);
  for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){
   const int S[3]={b,c,d};Key y{};
   for(int r=0;r<3;r++)for(int v=0;v<3;v++)y[3*r+(v+S[r])%3]=x[3*r+v];
   ids[packed(y)].push_back((a/10)*27+b+3*c+9*d);
  }
 }
 auto b=cyc({k[0],k[1],k[2]}),c=cyc({k[3],k[4],k[5]}),d=cyc({k[6],k[7],k[8]});
 uint64_t n=0,witness=0;
 FILE* out=fopen(argv[6],"w");assert(out);
 for(unsigned i=lo;i<hi;i++){
  const auto& x=hs[i];R r{};
  for(int j=0;j<10;j++)r[j]=1+3*buf[10*i+j];
  for(const auto& v:b)for(const auto& w:c)for(const auto& z:d){
   Key y{};bool ok=true;
   for(int j=0;j<9;j++){y[j]=x[j]+(j<3?v[j]:j<6?w[j-3]:z[j-6]);if(y[j]<0||y[j]>10){ok=false;break;}}
   if(!ok)continue;
   auto it=ids.find(packed(y));if(it==ids.end())continue;
   for(unsigned u:it->second){
    for(int j=0;j<10;j++)r[10+j]=2+3*c3(buf[10*(u/27)+j],u%27,2);
    n++;if(neutral(r)==6)witness++;else fprintf(out,"%u %u\n",i*27,u);
   }
  }
 }
 fclose(out);cout<<"key "<<kid<<" range "<<lo<<" "<<hi<<" pairs "<<n<<" six "<<witness<<" residual "<<n-witness<<" digest "<<hashv<<"\n";
}
