#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <chrono>
#include <unordered_map>
using namespace std;
using U=uint64_t;
struct F { array<U,4> b{}; bool operator==(F const&)const=default;
 auto operator<=>(F const&)const=default;
 void set(int i){b[i>>6]|=U(1)<<(i&63);}
 bool has(int i)const{return b[i>>6]>>(i&63)&1;}
 int size()const{int n=0;for(U a:b)n+=popcount(a);return n;}
 void add(F f){for(int i=0;i<4;i++)b[i]|=f.b[i];}
};
struct Hash {size_t operator()(F const&f)const{size_t h=0;for(auto x:f.b)h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);return h;}};
template<class Fn> void each(F const&f,Fn fn){
 for(int i=0;i<4;i++)for(U u=f.b[i];u;u&=u-1)fn(64*i+countr_zero(u));
}
int pm[120][32], ip[120], pl[120][256],lm[256],rm[256],tau[256];F full{{~U(0),~U(0),~U(0),~U(0)}};
uint16_t xs[16][65536];
void init(){
 for(int d=0;d<16;d++)for(unsigned b=1;b<65536;b++) xs[d][b]=xs[d][b&(b-1)]|uint16_t(1<<(countr_zero(b)^d));
 array<int,5>P{0,1,2,3,4};int t=0;
 do{
  for(int m=0;m<32;m++)for(int j=0;j<5;j++)pm[t][m]|=(m>>j&1)<<P[j];
  for(int i=0;i<256;i++){
   int p=i>>4,v=i&15,x=0,y=0;
   p|=(popcount(unsigned(p))%2)<<4;
   v|=(1^(popcount(unsigned(v))%2))<<4;
   for(int j=0;j<5;j++){x|=(p>>j&1)<<P[j];y|=(v>>j&1)<<P[j];}
   pl[t][i]=16*(x&15)+(y&15);
  }
  t++;
 }while(next_permutation(P.begin(),P.end()));
 for(int i=0;i<120;i++)for(int j=0;j<120;j++){bool b=true;for(int k=0;k<5;k++)b&=pm[i][pm[j][1<<k]]==1<<k;if(b)ip[i]=j;}
 for(int i=0;i<256;i++){int p=i>>4,v=i&15;lm[i]=16*v+p;rm[i]=16*(p^v)+v;tau[i]=16*p+(v^p);}
}
F tr(F const&f,const int* m){F g;each(f,[&](int i){g.set(m[i]);});return g;}
F canon(F f){
 auto c=f;
 for(int i=1;i<120;i++)c=min(c,tr(f,pl[i]));
 return c;
}
int rich(F f){
 for(int h=0;h<16;h++)if((f.b[h/4]>>(16*(h%4))&65535)==65535)return 1;
 for(int v=0;v<16;v++){
  if((f.b[0]>>v&0x0001000100010001ull)!=0x0001000100010001ull)continue;
  bool yes=true;
  for(int i=1;i<4;i++)if((f.b[i]>>v&0x0001000100010001ull)!=0x0001000100010001ull){yes=false;break;}
  if(yes)return 2;
 }
 return 0;
}

bool hasTrans(F f,int delta){
 int h=delta>>6,l=delta&63;
 for(int i=0;i<4;i++){
  U n=f.b[i];
  if(l&1)n=((n&0x5555555555555555ll)<<1)|((n>>1)&0x5555555555555555ll);
  if(l&2)n=((n&0x3333333333333333ll)<<2)|((n>>2)&0x3333333333333333ll);
  if(l&4)n=((n&0x0f0f0f0f0f0f0f0fll)<<4)|((n>>4)&0x0f0f0f0f0f0f0f0fll);
  if(l&8)n=((n&0x00ff00ff00ff00ffll)<<8)|((n>>8)&0x00ff00ff00ff00ffll);
  if(l&16)n=((n&0x0000ffff0000ffffll)<<16)|((n>>16)&0x0000ffff0000ffffll);
  if(l&32)n=(n<<32)|(n>>32);
  if(n!=f.b[i^h])return false;
 }
 return true;
}
bool pairStab(F f){
 if(f.size()%4)return false;
 for(unsigned i=1;i<16;i++)if(popcount(i)<=2&&hasTrans(f,i)&&hasTrans(f,16*i))return true;
 return false;
}
vector<int> stabs(F f){
 vector<int> v;unsigned start=256;
 each(f,[&](int x){start=min(start,unsigned(x));});
 each(f,[&](int x){if(hasTrans(f,start^x))v.push_back(start^x);});
 return v;
}
inline uint16_t row(F f, int p){return f.b[p/4]>>(16*(p%4));}
F conv(F f,F g){
 F z;
 int na[16],nb[16];uint16_t A[16],B[16];
 for(int p=0;p<16;p++){
  A[p]=row(f,p);B[p]=row(g,p);na[p]=popcount(A[p]);nb[p]=popcount(B[p]);
 }
 for(int k=0;k<16;k++){
  unsigned out=0;
  for(int a=0;a<16&&out!=65535;a++){
   int b=a^k;if(!A[a]||!B[b])continue;
   if(na[a]+nb[b]>16){out=65535;break;}
   unsigned x=A[a],y=B[b];if(na[a]>nb[b])swap(x,y);
   for(;x;x&=x-1)out|=xs[countr_zero(x)][y];
  }
  z.b[k/4]|=U(out)<<(16*(k%4));
 }
 return z;
}
F combine(F f,F g){
 if(f.size()+g.size()>256)return full;
 F z=conv(tr(f,lm),tr(g,rm));if(z!=full)z.add(tr(z,tau));
 return z;
}


struct C { array<uint8_t,16> a{}; bool operator==(C const&)const=default; };
int swapped[18], product[18][18], mergeC[18][18], ok[18][18];
vector<unsigned> masks{0};
unsigned pt(int u,int v){return 1u<<(5*u+v);}
void eachPair(unsigned x,auto fn){for(;x;x&=x-1){int i=countr_zero(x);fn(i/5,i%5);}}
unsigned canonC(unsigned x){
 unsigned d=x;
 eachPair(x,[&](int a,int b){eachPair(x,[&](int c,int e){
  if((c>a||e>b)&&c>=a&&e>=b)d&=~pt(a,b);
 });});return d;
}
int idC(unsigned h){auto i=find(masks.begin(),masks.end(),h);if(i==masks.end())abort();return i-masks.begin();}
void initC(){
 for(int u=0;u<=4;u++)for(int v=0;v<=4;v++)if(abs(v-u)<=1)masks.push_back(pt(u,v));
 for(int u=0;u<4;u++)masks.push_back(pt(u,u+1)|pt(u+1,u));
 if(masks.size()!=18)abort();
 for(int i=0;i<18;i++){
  unsigned s=0;eachPair(masks[i],[&](int a,int b){s|=pt(b,a);});swapped[i]=idC(s);
  for(int j=0;j<18;j++){
   mergeC[i][j]=idC(canonC(masks[i]|masks[j]));
   unsigned cand=0;
   eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){
    int x=a+c,y=b+d;
    cand|=pt(min({4,x,1+y}),min({4,y,1+x}));
    ok[i][j]|=x>=4&&y>=4;
   });});
   product[i][j]=idC(canonC(cand));
  }
 }
}
C cp(C c,int p){
 C d;for(int m=0;m<16;m++){
  int q=pm[p][m];
  if(q<16)d.a[q]=c.a[m];
  else d.a[31^q]=swapped[c.a[m]];
 }
 return d;
}
C fork(C a,C b){
 C c;for(int m=0;m<16;m++)c.a[m]=product[a.a[m]][b.a[m]];
 return c;
}
bool raise(C &a,C b){
 bool ch=false;
 for(int m=0;m<16;m++){
  int q=mergeC[a.a[m]][b.a[m]];
  if(q!=a.a[m]){ch=true;a.a[m]=q;}
 }
 return ch;
}
bool robust(C a,C b){for(int m=1;m<16;m++)if(!ok[a.a[m]][b.a[m]])return false;return true;}

#include <unordered_set>
struct Vary{F f;C c;};
struct Ord{F f;C c;vector<Vary> O;int n;};
vector<Ord> basecases,small,Vertical,extra;
int support(F f){
 unsigned m=0;
 each(f,[&](int z){
  int p=z>>4,v=z&15;
  m|=p|v;
  if((popcount(unsigned(p))&1)||!(popcount(unsigned(v))&1))m|=16;
 });
 return m;
}
int hats(F x){
 int z=0;
 for(int a=0;a<16;a++){
  bool yes=true;for(int b=0;b<16;b++)if(!x.has(16*b+a)){yes=false;break;}
  if(yes)z|=1<<a;
 }
 return z;
}
int cabs(F f){int z=0;for(int a=0;a<16;a++)if(row(f,a)==65535)z|=1<<a;return z;}
pair<int,int> scalar(F f){
 int p=0,v=0;for(int i=0;i<16;i++){int z=row(f,i);if(z)p|=1<<i;v|=z;}return {p,v};
}
Ord variants(F f,C c){
 Ord x{f,c,{},f.size()};
 unordered_set<F,Hash> I;
 for(int p=0;p<120;p++){
  F g=tr(f,pl[p]);if(I.insert(g).second)x.O.push_back({g,cp(c,p)});
 }
 return x;
}
void load(char const* name){
 ifstream R(name);F f;C c;
 while(R>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int j;R>>j;c.a[m]=j;}
  if(support(f)==31)basecases.push_back(variants(f,c));
  if(!rich(f)&&popcount(unsigned(scalar(f).second))<=4)small.push_back(variants(f,c));
  if(cabs(f)&&!hats(f)&&popcount(unsigned(cabs(f)))<=4)Vertical.push_back({f,c,{},f.size()});
 }
}
void raiseMap(C &x,C const& y){for(int i=0;i<16;i++)x.a[i]=mergeC[x.a[i]][y.a[i]];}
void buildExtra(){
 unordered_map<F,C,Hash> fcs;
 size_t checks=0,kept=0;
 for(auto const& o:Vertical){
  F L=tr(o.f,lm);
  for(auto const& r:small){
   if(o.n+r.n>256)continue;
   for(auto const& Q:r.O){
    checks++;
    F P=conv(L,tr(Q.f,rm));if(P==full)continue;
    P.add(tr(P,tau));if(cabs(P)||pairStab(P))continue;
    if(popcount(unsigned(hats(P)))>4)continue;
    kept++;raiseMap(fcs[P],fork(o.c,Q.c));
   }
  }
 }
 struct Ref{int j,p;};
 unordered_map<F,Ref,Hash> R;vector<vector<int>> sym;
 for(auto const& [x,c]:fcs){
  auto o=R.find(x);
  if(o==R.end()){
   F y=canon(x);int j=extra.size();
   extra.push_back({y,{},{},y.size()});sym.emplace_back();
   for(int p=0;p<120;p++){
    F z=tr(y,pl[p]);R.emplace(z,Ref{j,ip[p]});if(z==y)sym[j].push_back(p);
   }o=R.find(x);
  }
  auto [j,p]=o->second;auto d=cp(c,p);
  for(int u:sym[j])raiseMap(extra[j].c,cp(d,u));
 }
 for(auto &a:extra)a=variants(a.f,a.c);
 cerr<<"extra H-only joins "<<checks<<" kept "<<kept<<" raw "<<fcs.size()<<" canonical "<<extra.size()<<endl;
}
bool meet(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&b.b[i])return true;return false;}
bool existsBad(F f,C c,vector<Ord> const& T){
 int n=f.size();auto [P,V]=scalar(f);
 for(auto const& t:T){
  if(n+t.n>256)continue;
  if((P==65535&&cabs(t.f))||(V==65535&&hats(t.f)))continue;
  if(popcount(unsigned(hats(t.f)))>16-popcount(unsigned(V)))continue;
  for(auto const& y:t.O)
   if(!meet(f,y.f)&&robust(c,y.c))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();load(argv[1]);
 cerr<<"basecases full support "<<basecases.size()<<" small thin "<<small.size()<<" V-only small anchors "<<Vertical.size()<<endl;
 buildExtra();
 ifstream R(argv[2]);ofstream W(argv[3]);
 F f;string cuts;int n=0,baseFail=0,byV=0,byP=0;
 while(R>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]>>cuts){
  n++;if(cuts.size()!=32)abort();C c;
  for(int m=0;m<16;m++)c.a[m]=idC(pt(cuts[m]-'0',cuts[31^m]-'0'));
  auto [P,V]=scalar(f);
  if(!existsBad(f,c,basecases)){
   if(V==65535){byV++;continue;}
   if(P==65535&&popcount(unsigned(V))>=12&&!existsBad(f,c,extra)){byP++;continue;}
  } else baseFail++;
  for(auto u:f.b)W<<hex<<u<<" ";W<<cuts<<"\n";
  if(n%100==0)cerr<<"seen "<<n<<" basefail "<<baseFail<<" P full solved "<<byP<<" V full solved "<<byV<<endl;
 }
 cerr<<"FINISHED tested "<<n<<" basefail "<<baseFail<<" P full solved "<<byP<<" V full solved "<<byV<<" residual "<<n-byP-byV<<endl;
}
