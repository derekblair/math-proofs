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

struct Ref{int i,p;};
struct State{F f;C c;vector<pair<F,int>> orbit;vector<F> right;vector<int> stabilizer;};
vector<State> table[4];
unordered_map<F,Ref,Hash> refs[4];
Ref insert(F f,int k){
 auto &d=refs[k];auto &s=table[k];
 if(auto it=d.find(f);it!=d.end())return it->second;
 F c=canon(f);
 int j=s.size();
 State set{c};
 for(int p=0;p<120;p++){
  F x=tr(c,pl[p]);
  if(x==c)set.stabilizer.push_back(p);
  if(d.emplace(x,Ref{j,ip[p]}).second){
   set.orbit.emplace_back(x,p);
   if(k==0)set.right.push_back(tr(x,rm));
  }
 }
 s.push_back(move(set));return d.at(f);
}
bool update(Ref t,C c,int k){
 auto &s=table[k][t.i];
 c=cp(c,t.p);bool ch=false;
 for(int q:s.stabilizer)ch|=raise(s.c,cp(c,q));
 return ch;
}
bool disjoint(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&b.b[i])return false;return true;}
F shifted(F a,int x){
 F b;
 for(int p=0;p<16;p++){
  int j=p^(x>>4);b.b[j/4]|=U(xs[x&15][row(a,p)])<<(16*(j%4));
 }
 return b;
}
bool mergedCoverage(F X,F Y){
 F D=conv(X,Y);
 F E=D;E.add(tr(D,lm));E.add(tr(D,rm));
 for(unsigned i=1;i<16;i++)if(popcount(i)<=2){
  auto e=E;e.add(shifted(E,i));e.add(shifted(e,16*i));
  if(e!=full)return false;
 }
 return true;
}
int main(int argc,char **argv){
 init();initC();if(argc<4||argc>5)return 2;
 ifstream ordinary(argv[1]),special(argv[2]),seeds(argv[3]);
 if(!ordinary||!special||!seeds)return 2;
 ofstream dump;
 if(argc==5){dump.open(argv[4]);if(!dump)return 2;}
 F f;C c;
 while(ordinary>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){
   int x;if(!(ordinary>>x)||x<0||x>=18)return 3;
   c.a[i]=x;
  }
  int k=rich(f)?1:0;
  update(insert(f,k),c,k);
 }
 if(table[0].size()!=3796||table[1].size()!=48011)return 3;
 vector<F> v;
 while(special>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3])v.push_back(f);
 sort(v.begin(),v.end(),[](F a,F b){int u=a.size(),v=b.size();return u!=v?u<v:a<b;});
 for(F x:v)insert(x,2);
 string s;
 while(seeds>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]>>s){
  if(pairStab(f))continue;
  if(!refs[2].contains(f))return 4;
  U code=stoull(s,nullptr,16);
  for(int m=0;m<16;m++){
   int j=m<8?m:15^m,z=(code>>(5*j))&31;
   if(z>=18)return 4;
   c.a[m]=m<8?z:swapped[z];
  }
  update(refs[2].at(f),c,2);
 }
 auto &thin=table[2],&ord=table[0];
 vector<int> oo(ord.size());
 for(int i=0;i<oo.size();i++)oo[i]=i;
 sort(oo.begin(),oo.end(),[&](int a,int b){return ord[a].f.size()<ord[b].f.size();});
 size_t joins=0;
 for(int l=0;l<thin.size();){
  int e=l+1;while(e<thin.size()&&thin[l].f.size()==thin[e].f.size())e++;
  struct Join{int s,o,p,i,q,k;};
  vector<Join> ts;
  for(int i=l;i<e;i++){
   F L=tr(thin[i].f,lm);int n=thin[i].f.size();
   for(int j:oo){
    if(n+ord[j].f.size()>256)break;
    for(int z=0;z<ord[j].orbit.size();z++){
     int p=ord[j].orbit[z].second;F w=conv(L,ord[j].right[z]);joins++;
     if(w==full)continue;
     w.add(tr(w,tau));
     if(w==full||pairStab(w))continue;
     int k=2+(rich(w)!=0);
     Ref t;
     if(k==3)t=insert(w,k);
     else{
      auto h=refs[k].find(w);
      if(h==refs[k].end()){cerr<<"thin table not closed"<<endl;return 5;}
      t=h->second;
     }
     ts.push_back(Join{i,j,p,t.i,t.p,k});
    }
   }
  }
  bool again;int rounds=0;
  do{
   again=false;rounds++;
   for(auto t:ts){
    auto c=fork(thin[t.s].c,cp(ord[t.o].c,t.p));
    if(update({t.i,t.q},c,t.k)&&t.k==2&&t.i<e)again=true;
   }
  }while(again);
  cerr<<"profile size "<<thin[l].f.size()<<" special thin "<<e-l<<" special births "<<table[3].size()<<" transitions "<<ts.size()<<" rounds "<<rounds<<" joins "<<joins<<endl;
  l=e;
 }
 vector<pair<int,int>> ordinaryOrder,specialOrder;
 for(int k:{0,1})for(int j=0;j<table[k].size();j++)ordinaryOrder.push_back({k,j});
 for(int k:{2,3})for(int j=0;j<table[k].size();j++)specialOrder.push_back({k,j});
 auto cmp=[&](auto a,auto b){
  return table[a.first][a.second].f.size()<table[b.first][b.second].f.size();
 };
 sort(ordinaryOrder.begin(),ordinaryOrder.end(),cmp);
 vector<vector<bool>> hor(4);
 vector<vector<int>> card(4);
 for(int kk=0;kk<4;kk++)for(auto const& b:table[kk]){
  bool has=false;
  if(kk&1)for(int v=0;v<16;v++){
   bool fullrow=true;
   for(int p=0;p<16;p++)if(!b.f.has(16*p+v)){fullrow=false;break;}
   if(fullrow){has=true;break;}
  }
  hor[kk].push_back(has);card[kk].push_back(b.f.size());
 }
 size_t disj=0,possible=0,good=0,bad=0,at=0;
 for(auto [k,i]:specialOrder){
  auto const &A=table[k][i];
  int n=card[k][i];
  for(auto [l,j]:ordinaryOrder){
   auto const&B=table[l][j];
   int m=card[l][j];
   if(n+m>256)break;
   if(k==3&&l==1&&(hor[k][i]||hor[l][j]))continue;
   bool allowed=(k==3&&l==0&&n>128&&m<=8)||(k==2&&l==1&&m>128&&n<=8);
   for(auto [y,p]:B.orbit){
    if(!disjoint(A.f,y))continue;
    disj++;
    auto q=cp(B.c,p);
    if(!robust(A.c,q))continue;
    possible++;
    if(!mergedCoverage(A.f,y))continue;
    if(allowed)good++;
    else{bad++;if(bad<=7)cerr<<"outside "<<n<<" "<<m<<" types "<<k<<" "<<l<<endl;}
    if(dump){
     dump<<hex;
     for(U u:A.f.b)dump<<u<<" ";
     for(U u:y.b)dump<<u<<" ";
     for(auto u:A.c.a)dump<<unsigned(u)<<" ";
     for(auto u:q.a)dump<<unsigned(u)<<" ";
     dump<<dec<<k<<" "<<l<<"\n";
    }
   }
  }
  if(++at%1000==0)cerr<<"terminal "<<at<<"/"<<specialOrder.size()<<" disjoint "<<disj<<" cutpossible "<<possible<<" allowed "<<good<<" outside "<<bad<<endl;
 }
 cerr<<"FINISHED one-special thin "<<thin.size()<<" birth "<<table[3].size()<<" joins "<<joins<<" disj "<<disj<<" cutpossible "<<possible<<" allowed "<<good<<" outside "<<bad<<endl;
}
