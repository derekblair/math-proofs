#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <unordered_set>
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

using CM=array<uint8_t,32>;
using C4=array<uint8_t,16>;
int PV4[24][4],P4mask[24][16],P4col[24][64];
int qconv[256],CutA[2][32],CutB[2][32],permB[4]={0,2,1,3},permC[4]={0,3,2,1};
void initHelly(){
 array<int,4>b{0,1,2,3};int k=0;
 do {
  for(int i=0;i<4;i++)PV4[k][i]=b[i];
  for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)P4mask[k][m]|=1<<b[i];
  for(int x=0;x<64;x++){
   int a=x|((1^(x&3)^(x>>2&3)^(x>>4&3))<<6),y=0;
   for(int i=0;i<4;i++)y|=(a>>(2*i)&3)<<(2*b[i]);
   P4col[k][x]=y&63;
  }
  k++;
 }while(next_permutation(b.begin(),b.end()));
 for(int x=0;x<256;x++){
  int p=0,v=0;
  for(int j=0;j<4;j++){p|=(x>>(2*j+1)&1)<<j;v|=(x>>(2*j)&1)<<j;}
  qconv[x]=16*p+v;
 }
 // Private A,B each have two visible labels; the inferred fifth is B's
 // third visible label in case 3, or the one all-three label in case 4.
 for(int m=0;m<32;m++){
  CutA[0][m]=(m&3)<<1;
  CutB[0][m]=(m>>2)<<1;
  CutA[1][m]=((m&3)<<1)|((m&16)>>1);
  CutB[1][m]=((m&12)>>1)|((m&16)>>1);
 }
}
U perm4(U x,int p){
 U y=0;for(;x;x&=x-1)y|=U(1)<<P4col[p][countr_zero(x)];
 return y;
}
bool pure4(U f){
 if(popcount(f)%4)return false;
 for(int i=0;i<4;i++)for(int j=0;j<i;j++){
  int g=(1<<(2*j))|(i<3?1<<(2*i):0);
  bool ok=true;for(U x=f;x;x&=x-1){int t=countr_zero(x);
   if(!(f>>(t^g)&1)||!(f>>(t^(2*g))&1)){ok=false;break;}
  }
  if(ok)return true;
 }
 return false;
}
struct Arm{C4 c;array<uint16_t,4> B,C;};
vector<Arm> inputs[2];
void load4(char const* path){
 ifstream f(path);unordered_map<U,C4> pool[2];U a;string v;
 int n=0;
 while(f>>hex>>a>>v){
  n++;if(v.size()!=16)abort();
  if(pure4(a))continue;
  int s=0;for(int i=0;i<4;i++)if(v[1<<i]!='0')s++;
  if(s!=3&&s!=4)continue;
  if(popcount(a)==(1<<(2*(s-1))))continue; // full on active support
  for(int p=0;p<24;p++){
   C4 c;for(int m=0;m<16;m++)c[P4mask[p][m]]=v[m]-'0';
   bool right=true;for(int i=0;i<4;i++)right&=((c[1<<i]>0)==(i<s));
   if(!right)continue;
   auto g=perm4(a,p);auto &d=pool[s-3][g];
   for(int k=0;k<16;k++)d[k]=max(d[k],c[k]);
  }
 }
 if(n!=2871)abort();
 for(int s=0;s<2;s++)for(auto [f,c]:pool[s]){
  Arm a{c,{},{}};
  for(U v=f;v;v&=v-1){
   int x=countr_zero(v),y=0,z=0;
   for(int i=0;i<3;i++){
    y|=permB[x>>(2*i)&3]<<(2*i);
    z|=permC[x>>(2*i)&3]<<(2*i);
   }
   a.B[y&3]|=1u<<(y>>2);
   a.C[z&3]|=1u<<(z>>2);
  }
  inputs[s].push_back(a);
 }
}
F pairF(Arm const&a,Arm const&b){
 F std,ret;
 for(int h=0;h<4;h++)for(unsigned t=b.C[h];t;t&=t-1){
  int j=countr_zero(t);
  std.b[j/4]|=U(a.B[h])<<(16*(j%4));
 }
 each(std,[&](int j){int z=qconv[j];ret.set(z);ret.set(tau[z]);});
 return ret;
}
int rcut(Arm const&a,Arm const&b,int k,int h,int m){
 return min({4,a.c[CutA[k][m]|h]+b.c[CutB[k][m]|h],
                1+a.c[15^(CutA[k][m]|h)]+b.c[15^(CutB[k][m]|h)]});
}
CM cpmax(CM a,int p){
 CM d{};
 for(int m=0;m<32;m++)d[pm[p][m]]=a[m];return d;
}
struct Five{F f;C c;bool h;vector<pair<F,C>> O;};
vector<Five> ordinary;
unordered_map<F,C,Hash> othin;
bool hasH(F f){
 for(int i=0;i<16;i++){
  bool yes=true;for(int j=0;j<16;j++)if(!f.has(16*j+i)){yes=false;break;}
  if(yes)return true;
 }
 return false;
}
int countSupport(F f){
 unsigned mask=0;
 each(f,[&](int z){
  int p=z>>4,v=z&15;
  if((popcount(unsigned(p))&1)||!(popcount(unsigned(v))&1))mask|=16;
  mask|=p|v;
 });
 return popcount(mask);
}
void load5(char const* path){
 ifstream r(path);F f;C c;
 while(r>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int d;if(!(r>>d)||d<0||d>=18)abort();c.a[i]=d;}
  if(!rich(f)){
   for(int j=0;j<120;j++){
    auto x=tr(f,pl[j]);
    othin.emplace(x,cp(c,j));
   }
  }
  if(countSupport(f)!=5)continue;
  bool h=hasH(f);
  if(h)continue; // if any atom is rich, intersection with H is immediate
  Five a{f,c,h,{}};
  unordered_set<F,Hash>I;
  for(int j=0;j<120;j++){
   F y=tr(f,pl[j]);if(I.insert(y).second)a.O.emplace_back(y,cp(c,j));
  }
  ordinary.push_back(move(a));
 }
 cerr<<"full-support suitable ordinary "<<ordinary.size()<<" all labeled ordinary thin "<<othin.size()<<endl;
}
bool covered(CM c,C q){
 for(int m=0;m<16;m++){
  bool yes=false;eachPair(masks[q.a[m]],[&](int a,int b){if(a>=c[m]&&b>=c[31^m])yes=true;});
  if(!yes)return false;
 }
 return true;
}
bool meet(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&b.b[i])return true;return false;}
int idFor(int a,int b){return idC(pt(a,b));}
int main(int argc,char **argv){
 init();initC();initHelly();
 if(argc!=6)return 2;
 int k=atoi(argv[3])-3;if(k!=0&&k!=1)return 2;
 load4(argv[1]);load5(argv[2]);
 cerr<<"raw arm profiles "<<inputs[k].size()<<" "<<inputs[1].size()<<" case "<<k+3<<endl;
 unordered_map<F,CM,Hash> atoms;
 size_t pairs=0,cutpossible=0,empty=0,fulln=0,pure=0;
 for(int i=0;i<inputs[k].size();i++){
  auto const&A=inputs[k][i];
  for(int j=0;j<inputs[1].size()&&(k==0||j<=i);j++){
   auto const&B=inputs[1][j];pairs++;
   if(rcut(A,B,k,1,0)<4)continue;
   cutpossible++;
   F Z=pairF(A,B);
   if(Z.size()==0){empty++;continue;}
   if(Z==full){fulln++;continue;}
   if(pairStab(Z)){pure++;continue;}
   auto &c=atoms[Z];
   for(int m=0;m<32;m++)
    c[m]=max(c[m],uint8_t(min(rcut(A,B,k,0,m),rcut(A,B,k,1,m))));
  }
  if(i%1000==0)cerr<<"left "<<i<<" raw "<<pairs<<" hidden-cutpossible "<<cutpossible<<" atoms "<<atoms.size()<<endl;
 }
 cerr<<"composition completed "<<pairs<<" hidden-cutpossible "<<cutpossible<<" empty "<<empty<<" full "<<fulln<<" pure "<<pure<<" atoms "<<atoms.size()<<endl;

 struct Amap{int i,p;};
 vector<pair<F,CM>> compressed;
 vector<vector<int>> syms;
 unordered_map<F,Amap,Hash> cache;
 for(auto const& [x,c]:atoms){
  auto z=cache.find(x);
  if(z==cache.end()){
   F f=canon(x);int k=compressed.size();
   compressed.emplace_back(f,CM{});syms.emplace_back();
   for(int p=0;p<120;p++){
    F y=tr(f,pl[p]);cache.emplace(y,Amap{k,ip[p]});
    if(y==f)syms.back().push_back(p);
   }
   z=cache.find(x);
  }
  auto q=z->second;auto d=cpmax(c,q.p);
  for(int p:syms[q.i]){
   auto e=cpmax(d,p);auto &f=compressed[q.i].second;
   for(int j=0;j<32;j++)f[j]=max(f[j],e[j]);
  }
 }
 cerr<<"canonical atoms "<<compressed.size()<<endl;
 atoms.clear();cache.clear();syms.clear();
 size_t richn=0,thinn=0,cover=0,gs=0,disj=0;
 ofstream seeds(argv[4]),ghosts(argv[5]);
 for(auto const& [x,c]:compressed){
  if(!rich(x)){
   thinn++;
   if(auto p=othin.find(x);p!=othin.end()&&covered(c,p->second)){cover++;continue;}
   for(auto w:x.b)seeds<<hex<<w<<" ";
   for(int m=0;m<32;m++)seeds<<dec<<int(c[m]);seeds<<"\n";
   continue;
  }
  if(richn%1000==0)cerr<<"rich terminal processed "<<richn<<" disjoint "<<disj<<" cutpossible "<<gs<<endl;
  richn++;bool h=hasH(x);int n=x.size();
  C xcuts;for(int m=0;m<16;m++)xcuts.a[m]=idFor(c[m],c[31^m]);
  for(auto const&y:ordinary){
   if(y.f.size()+n>256)continue;
   if(h&&rich(y.f))continue;
   for(auto const& [Y,z]:y.O){
    if(meet(x,Y))continue;
    bool valid=true;
    for(int m=1;m<16;m++)if(!ok[xcuts.a[m]][z.a[m]]){valid=false;break;}
    disj++;
    if(!valid)continue;
    gs++;
    if(gs<=12)cerr<<"rich disjoint cutpossible "<<x.size()<<" "<<Y.size()<<endl;
    for(auto w:x.b)ghosts<<hex<<w<<" ";for(auto w:Y.b)ghosts<<hex<<w<<" ";ghosts<<dec<<"\n";
   }
  }
 }
 cerr<<"FINISHED Helly "<<k+3<<"+4+5 thin "<<thinn<<" ordinary-covered "<<cover<<" thin seeds "<<thinn-cover
    <<" rich "<<richn<<" disjoint rich-pairs "<<disj<<" cutpossible rich "<<gs<<endl;
}
