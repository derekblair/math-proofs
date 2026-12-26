#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
using namespace std;
constexpr int N=81, K=2401, OFF=1200, L=20, W=2146412;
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
 for(int k=2;k<L;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
  auto &s=sig[idx(r[i],r[j],r[k])];
  for(int p=0;p<2;p++)if(s[p]==OFF){literal(r,{{i,j,k,p}});return 3;}
 }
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
int main(){
 setup();
 ifstream f("PROFILES.bin",ios::binary),g("LIGHT-TWINS-EXTRA.bin",ios::binary);
 vector<char> prof((istreambuf_iterator<char>(f)),{});
 assert(prof.size()==423820);
 FILE* o=fopen("LIGHT-TWINS-EXTRA-SURVIVORS.txt","w");assert(o);
 int n=0,a=0,b=0,res=0;array<unsigned char,8> raw{};
 while(g.read(reinterpret_cast<char*>(raw.data()),raw.size())){
  R r{};array<unsigned,2> X{};
  for(int t=0;t<2;t++){
   unsigned id=0;for(int k=0;k<4;k++)id|=unsigned(raw[t*4+k])<<(k*8);
   assert(id<27*42382u);X[t]=id;const int z=id%27,i=id/27;
   for(int j=0;j<10;j++)r[10*t+j]=t+1+3*c3(prof[10*i+j],z,3-t);
  }
  array<array<int,3>,10> hh{};
  for(int x:r)for(int j=0;j<10;j++)hh[j][dif[x][j]]++;
  for(int j=0;j<7;j++)for(int u:hh[j])assert(u<=10);bool more=false;for(int j=7;j<10;j++)for(int u:hh[j])if(u>10)more=true;assert(more);
  feed(n);n++;
  const int m=neutral(r);
  if(m==3)a++;else if(m==6)b++;else {res++;fprintf(o,"%u %u\n",X[0],X[1]);}
 }
 assert(g.eof()&&g.gcount()==0&&n==W);
 fclose(o);
 cout<<"candidates "<<n<<" neutral-three "<<a<<" neutral-six "<<b<<" unresolved "<<res<<" witness digest "<<hashv<<"\n";
}
