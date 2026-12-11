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
constexpr int N=81, K=2401, OFF=1200, L=25;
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




using Hist=array<array<int,3>,10>;
const array<int,6> take{1,2,3,7,8,9};
uint64_t key(const Hist& x){uint64_t k=0;for(int q:take){for(int v=0;v<2;v++)k=(k<<4)|x[q][v];}return k;}
int fullNeutral(const R&r){
 for(int k=2;k<L;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
  const auto& S=sig[idx(r[i],r[j],r[k])];
  for(int p=0;p<6;p++)if(S[p]==OFF){literal(r,{{i,j,k,p}});return 3;}
 }
 return neutral(r);
}
int moment(const array<int,3>& x){return (x[1]+2*x[2])%3;}
bool admissible(array<int,3> x){
 sort(x.begin(),x.end());
 return x==array<int,3>{5,10,10}||x==array<int,3>{6,9,10}||x==array<int,3>{7,8,10}||x==array<int,3>{7,9,9}||x==array<int,3>{8,8,9};
}

struct PrefixExact {
 uint32_t goodMask=0;
 array<bool,27> has{};
 array<T,27> witness{};
 array<vector<T>,K> triples;
 int off;
 PrefixExact(R r,int p,int q):off(p+q){
  for(int t=0;t<27;t++){
   r[off]=3*t;
   for(int i=0;i<p&&!has[t];i++)for(int j=p;j<off&&!has[t];j++){
    const auto& S=sig[idx(r[i],r[j],r[off])];
    for(int a=0;a<6;a++)if(S[a]==OFF){has[t]=true;goodMask|=1u<<t;witness[t]={i,j,off,a};literal(r,{witness[t]});break;}
   }
  }
  for(int k=2;k<off;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
   const auto& S=sig[idx(r[i],r[j],r[k])];
   for(int a=0;a<6;a++)if(S[a]>=0)triples[S[a]].push_back({i,j,k,a});
  }
 }
 int check(const R& r)const{
  for(int k=off;k<L;k++){
   assert(r[k]%3==0);int t=r[k]/3;
   if(has[t]){auto w=witness[t];w.k=k;literal(r,{w});return 3;}
  }
  for(int x:used)seen[x].clear();
  used.clear();
  for(int k=off;k<L;k++){
   for(int j=1;j<k;j++)for(int i=0;i<j;i++){
    const auto& S=sig[idx(r[i],r[j],r[k])];
    for(int a=0;a<6;a++)if(S[a]>=0){
     T t{i,j,k,a};
     for(const auto& u:triples[2*OFF-S[a]])if(!(u.bits()&t.bits())){literal(r,{u,t});return 6;}
     for(const auto& u:seen[2*OFF-S[a]])if(!(u.bits()&t.bits())){literal(r,{u,t});return 6;}
    }
   }
   for(int j=1;j<k;j++)for(int i=0;i<j;i++){
    const auto& S=sig[idx(r[i],r[j],r[k])];
    for(int a=0;a<6;a++)if(S[a]>=0){auto &v=seen[S[a]];if(v.empty())used.push_back(S[a]);v.push_back({i,j,k,a});}
   }
  }
  return 0;
 }
};
int main(int argc,char**argv){
 assert(argc>=7);setup();
 const int p=stoi(argv[4]),q=stoi(argv[5]),off=p+q,zlen=L-off,anchorMoment=(p+2*q)%3;
 assert(8<=p&&p<=10&&8<=q&&q<=10&&5<=zlen&&zlen<=8);
 ifstream a(argv[1],ios::binary),b(argv[2],ios::binary),zfile(argv[3],ios::binary);assert(a&&b&&zfile);
 vector<unsigned char> A((istreambuf_iterator<char>(a)),{}),B((istreambuf_iterator<char>(b)),{}),Z((istreambuf_iterator<char>(zfile)),{});
 assert(!A.empty()&&!B.empty()&&!Z.empty()&&A.size()%p==0&&B.size()%q==0&&Z.size()%zlen==0);
 using H=array<int,3>;
 using K=array<H,3>;
 auto encode=[](const K& h){uint64_t k=0;for(const auto& v:h)for(int j=0;j<2;j++)k=(k<<4)|v[j];return k;};
 struct Bucket { vector<unsigned> ids; vector<uint64_t> byType; int blocks=0; };
 unordered_map<uint64_t,Bucket> I;
 vector<array<uint8_t,9>> pairMargins(Z.size()/zlen*27);
 vector<uint32_t> supportMask(Z.size()/zlen*27);
 for(unsigned i=0;i<Z.size()/zlen;i++)for(int z=0;z<27;z++){
  K x{};auto& k=pairMargins[i*27+z];
  for(int j=0;j<zlen;j++){
   int c=3*c3(Z[zlen*i+j],z,0);supportMask[i*27+z]|=1u<<(c/3);
   for(int q=1;q<=3;q++)x[q-1][dif[c][q]]++;
   for(int q=7;q<=9;q++)k[3*(q-7)+dif[c][q]]++;
  }
  I[encode(x)].ids.push_back(i*27+z);
 }
 for(auto& [key,U]:I){
  U.blocks=(U.ids.size()+63)/64;U.byType.assign(27*U.blocks,0);
  for(unsigned i=0;i<U.ids.size();i++){
   auto x=supportMask[U.ids[i]];
   while(x){int t=__builtin_ctz(x);x&=x-1;U.byType[t*U.blocks+i/64]|=1ull<<(i%64);}
  }
 }
 vector<H> margins;for(int x=5;x<=10;x++)for(int y=5;y<=10;y++){H g{x,y,L-x-y};if(admissible(g))margins.push_back(g);}
 assert(margins.size()==21);
 uint64_t inputs=0,compatible=0,profiles=0,threes=0,sixes=0,unresolved=0;
 for(int u=6;u<argc;u++){
  ifstream rfile(argv[u]);assert(rfile);
  string header;assert(getline(rfile,header)&&header.starts_with("key "));
  unsigned i,j;
  while(rfile>>i>>j){
   assert(i<A.size()/p&&j<B.size()/q*27);inputs++;R r{};
   for(int t=0;t<p;t++)r[t]=1+3*A[p*i+t];for(int t=0;t<q;t++)r[p+t]=2+3*c3(B[q*(j/27)+t],j%27,2);
   const PrefixExact prefix(r,p,q);
   array<H,10> x{};for(int t=0;t<off;t++)for(int q=0;q<10;q++)x[q][dif[r[t]][q]]++;
   array<vector<H>,3> choices;
   for(int q=0;q<3;q++)for(H J:margins){
    H H0{},G{};bool ok=true;
    for(int v=0;v<3;v++){H0[v]=J[v]-x[q+1][v];G[v]=H0[v]+x[q+4][v];if(H0[v]<0)ok=false;}
    if(ok&&admissible(G)){assert((moment(J)-moment(G)+3)%3==anchorMoment);choices[q].push_back(H0);}
   }
   for(const H& b:choices[0])for(const H& c:choices[1])for(const H& d:choices[2]){
    compatible++;auto it=I.find(encode(K{b,c,d}));if(it==I.end())continue;
    const auto &U=it->second;
    vector<uint64_t> eliminated(U.blocks);
    for(auto g=prefix.goodMask;g;g&=g-1){
     int t=__builtin_ctz(g);
     for(int j=0;j<U.blocks;j++)eliminated[j]|=U.byType[t*U.blocks+j];
    }
    // Each bit is set exactly when its hidden profile contains some recorded
    // prefix-specific witness type. The prefix builder literally verified
    // that witness, whose hidden position can be any occurrence of the type.
    for(auto u:eliminated){int s=__builtin_popcountll(u);profiles+=s;threes+=s;}
    for(unsigned pos=0;pos<U.ids.size();pos++){
     if((eliminated[pos/64]>>(pos%64))&1)continue;
     unsigned w=U.ids[pos];
     const auto& h=pairMargins[w];bool fit=true;
     for(int q=7;q<=9;q++){
      H t{};for(int v=0;v<3;v++)t[v]=x[q][v]+h[3*(q-7)+v];
      if(!admissible(t)){fit=false;break;}
     }
     if(!fit)continue;
     for(int t=0;t<zlen;t++)r[off+t]=3*c3(Z[zlen*(w/27)+t],w%27,0);
     array<H,10> fcheck{};for(int t=0;t<L;t++)for(int q=0;q<10;q++)fcheck[q][dif[r[t]][q]]++;
     bool exact=true;
     for(int q=0;q<10;q++)if(!admissible(fcheck[q]))exact=false;
     assert(exact);
     assert((fcheck[0]==H{zlen,p,q}));
     profiles++;const int ty=prefix.check(r);
     if(ty==3)threes++;else if(ty==6)sixes++;else{
      unresolved++;
      cout<<"residual "<<i<<" "<<j<<" "<<w<<" :";
      for(auto t:r)cout<<" "<<t;cout<<"\n";
     }
    }
   }
  }
 }
 cout<<"inputs "<<inputs<<" combinations "<<compatible<<" profiles "<<profiles<<" triples "<<threes<<" sixes "<<sixes<<" unresolved "<<unresolved<<" digest "<<hashv<<"\n";
}
