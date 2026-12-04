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


int main(int argc,char**argv){
 setup();
 const char* profiles=argc>1?argv[1]:"PROFILES.bin",*pairs=argc>2?argv[2]:"L6-PAIRS.bin";
 ifstream f(profiles,ios::binary),g(pairs,ios::binary);assert(f&&g);
 vector<unsigned char> prof((istreambuf_iterator<char>(f)),{});
 assert(!prof.empty()&&prof.size()%10==0);
 const unsigned maxID=27*(prof.size()/10);
 const auto bytes=g.seekg(0,ios::end).tellg();assert(bytes>=0&&bytes%38==0);
 const uint64_t total=bytes/38,lo=argc>3?stoull(argv[3]):0,hi=argc>4?stoull(argv[4]):total;
 assert(lo<=hi&&hi<=total);g.seekg(lo*38);
 FILE* o=fopen(argc>5?argv[5]:"L6-PAW-SURVIVORS.txt","w");assert(o);
 const array<int,3> Lm{9,10,10},Zm{11,9,9},Pm{10,11,8},Nm{10,8,11},Kz{1,-1,0},Kp{1,0,-1};
 const array<array<int,3>,3> heavy{Zm,Pm,Nm};
 constexpr array<const char*,25> phases{"0000","0001","0010","0011","0012","0110","0111","0120","0121","0122","1000","1001","1010","1011","1012","1020","1021","1022","1110","1111","1120","1121","1122","1220","1221"};
 array<uint64_t,25> n{},rot{},c{},s{};
 array<unsigned char,38> raw{};
 array<unsigned,2> prev{},front{},end{};
 for(uint64_t ord=lo;ord<hi;ord++){
  assert(g.read(reinterpret_cast<char*>(raw.data()),raw.size()));
  array<unsigned,2> X{};R r{};
  for(int t=0;t<2;t++){
   unsigned id=0;for(int k=0;k<4;k++)id|=unsigned(raw[4*t+k])<<(8*k);
   assert(id<maxID&&(t||id%27==0));X[t]=id;
   const unsigned z=id%27,i=id/27;
   for(int j=0;j<10;j++){assert(prof[10*i+j]<27);r[10*t+j]=t+1+3*c3(prof[10*i+j],z,3-t);}
  }
  if(ord==lo)front=X;else assert(prev<X);
  prev=X;end=X;
  array<array<int,3>,10> hh{};
  array<array<int,3>,3> first{},second{};
  for(int i=0;i<20;i++){
   const int x=r[i];for(int j=0;j<10;j++)hh[j][dif[x][j]]++;
   for(int j=0;j<3;j++){const int v=rows[x][j+1];if(i<10)first[j][v]++;else second[j][(v+1)%3]++;}
  }

  for(int v=0;v<3;v++)assert(first[1][v]==second[1][v]&&first[2][v]==second[2][v]);
  assert(raw[8]<3&&(raw[37]&254)==0);
  bool some=false;
  array<int,25> present{};
  for(int q=0;q<25;q++){
   const int bit=9*q, byte=9+bit/8, left=bit%8;
   const unsigned mask=((unsigned(raw[byte])|(unsigned(raw[byte+1])<<8))>>left)&511;
   const auto p=phases[q];
   const auto BK=p[0]=='0'?Kz:Kp;
   int b=-1;
   for(int t=0;t<3;t++){
    bool yes=true;
    for(int v=0;v<3;v++) if(second[0][v]-first[0][v]!=BK[h(v,t)])yes=false;
    if(yes){assert(b==-1);b=t;}
   }
   const array<array<int,3>,10> desired{Lm,Lm,Lm,Lm,heavy[p[0]-'0'],Lm,Lm,heavy[p[1]-'0'],heavy[p[2]-'0'],heavy[p[3]-'0']};
   unsigned m=0;
   if(b>=0)for(int c=0;c<3;c++)for(int d=0;d<3;d++){
    const array<int,10> shift{0,b,c,d,b,c,d,h(c,b),h(d,b),h(d,c)};
    bool ok=true;for(int j=0;j<10;j++)for(int v=0;v<3;v++)if(hh[j][v]>desired[j][h(v,shift[j])])ok=false;
    if(ok)m|=1u<<(c+3*d);
   }
   assert(m==mask&&(!m||b==raw[8]));
   if(m){some=true;present[q]=1;n[q]++;rot[q]+=__builtin_popcount(m);}
  }
  assert(some);
  const int z=neutral(r); // neutral three impossible within atlas/with only two A residues, see prior packet
  if(z==6){for(int q=0;q<25;q++)if(present[q])c[q]++;}
  if(z!=6){for(int q=0;q<25;q++)if(present[q])s[q]++;
    fprintf(o,"%llu %u %u\n",(unsigned long long)ord,X[0],X[1]);}
 }
 fclose(o);
 cout<<"range "<<lo<<" "<<hi<<" total "<<total<<" first "<<front[0]<<" "<<front[1]<<" last "<<end[0]<<" "<<end[1]<<"\n";
 for(int i=0;i<25;i++)cout<<"phase "<<i<<" pairs "<<n[i]<<" rotations "<<rot[i]<<" neutral-six "<<c[i]<<" unresolved "<<s[i]<<"\n";
 cout<<"witness digest "<<hashv<<"\n";
}
