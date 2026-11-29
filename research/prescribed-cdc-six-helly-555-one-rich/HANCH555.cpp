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

using W=uint16_t;
using Q=uint32_t;
W add16(W a,W b){
 if(!a||!b)return 0;
 if(popcount(a)+popcount(b)>16)return 65535;
 W c=0;
 if(popcount(a)>popcount(b))swap(a,b);
 for(;a&&c!=65535;a&=a-1)c|=xs[countr_zero(a)][b];
 return c;
}
Q scalar(F f){
 int p=0,v=0;for(int i=0;i<16;i++){int z=row(f,i);if(z)p|=1<<i;v|=z;}return (v<<16)|p;
}
Q anchor(F x){
 int H=0,L=0;
 for(int i=0;i<16;i++){
  if(row(x,i)==65535)L|=1<<i;
  bool full=true;for(int j=0;j<16;j++)if(!x.has(16*j+i)){full=false;break;}
  if(full)H|=1<<i;
 }
 return (H<<16)|L;
}
Q mapped(Q x,int p){
 int a=0,b=0;
 for(W s=x>>16;s;s&=s-1)a|=1<<(pl[p][countr_zero(s)]&15);
 for(W s=x;s;s&=s-1)b|=1<<(pl[p][16*countr_zero(s)]>>4);
 return (a<<16)|b;
}
struct Ref{int i,p;};
struct S { Q x; C cap,advanced;vector<pair<Q,int>> variants;vector<int> stab; };
vector<S> T[2];
unordered_map<Q,Ref> maps[2];
Ref insert(Q x,int typ){
 auto &D=maps[typ];auto &L=T[typ];
 if(auto z=D.find(x);z!=D.end())return z->second;
 Q y=x;for(int p=1;p<120;p++)y=min(y,mapped(x,p));
 int i=L.size();S a{y,{},{},{},{}};
 for(int p=0;p<120;p++){
  auto z=mapped(y,p);if(z==y)a.stab.push_back(p);
  if(D.emplace(z,Ref{i,ip[p]}).second)a.variants.emplace_back(z,p);
 }
 L.push_back(move(a));return D.at(x);
}
bool update(Ref r,C c,int typ,bool advanced){
 auto &a=T[typ][r.i];bool ch=false;
 C c0=cp(c,r.p);
 for(int p:a.stab){
  auto y=cp(c0,p);ch|=raise(a.cap,y);
  if(advanced)raise(a.advanced,y);
 }
 return ch;
}
int hi(Q x){return popcount(x>>16);}int lo(Q x){return popcount(W(x));}
int score(Q x){return popcount(x);}
Q joinAnchor(Q x,Q y){
 if(lo(x)>4)return 0;
 W h=x>>16,l=x,v=y>>16,p=y;
 if(h&&lo(y)>4)return 0;
 auto H=add16(h,p)|add16(l,v),L=int(add16(h,v));
 if(popcount(unsigned(H))>4||popcount(unsigned(L))>5)return 0;
 return (H<<16)|L;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();
 ifstream r(argv[1]);F f;C cuts;
 vector<pair<Q,C>> bases;
 while(r>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int t;r>>t;cuts.a[m]=t;}
  if(rich(f)){
   auto a=anchor(f);
   if(hi(a)>4||lo(a)>5)continue;
   insert(a,1);bases.emplace_back(a,cuts);
  }else{
   auto a=scalar(f);if(hi(a)>5)continue;
   update(insert(a,0),cuts,0,false);
  }
 }
 cerr<<"initial rich anchors "<<T[1].size()<<" thin side projections "<<T[0].size()<<endl;
 size_t joins=0;
 for(int i=0;i<T[1].size();i++){
  Q x=T[1][i].x;
  for(auto const& a:T[0])for(auto [y,p]:a.variants){
   Q z=joinAnchor(x,y);joins++;if(z)insert(z,1);
  }
 }
 cerr<<"anchor closure "<<T[1].size()<<" joins "<<joins<<endl;
 sort(T[1].begin(),T[1].end(),[](auto const& a,auto const&b){int x=score(a.x),y=score(b.x);return x==y?a.x<b.x:x<y;});
 for(int i=0;i<T[1].size();i++)
  for(auto [y,p]:T[1][i].variants)maps[1].at(y).i=i;
 for(auto [x,c]:bases)update(maps[1].at(x),c,1,false);
 auto &S=T[1],&O=T[0];
 for(int l=0;l<S.size();){
  int e=l+1;while(e<S.size()&&score(S[l].x)==score(S[e].x))e++;
  struct Trip{int j,k,p;Ref to;};
  vector<Trip> T;
  for(int j=l;j<e;j++)for(int k=0;k<O.size();k++)for(auto [s,p]:O[k].variants){
   auto z=joinAnchor(S[j].x,s);
   if(z)T.push_back({j,k,p,maps[1].at(z)});
  }
  bool again;int rounds=0;
  do{
   again=false;rounds++;
   for(auto t:T){
    auto c=fork(S[t.j].cap,cp(O[t.k].cap,t.p));
    if(update(t.to,c,1,true)&&t.to.i<e)again=true;
   }
  }while(again);
  cerr<<"sat score "<<score(S[l].x)<<" count "<<e-l<<" transitions "<<T.size()<<" rounds "<<rounds<<endl;
  l=e;
 }

 ifstream A(argv[2]);ofstream out(argv[3]);
 Q mask;C needs;
 uint64_t cmp=0,fits=0,possible=0,inh=0;
 int tested=0;
 while(A>>hex>>mask){
  for(int i=0;i<16;i++){int r;A>>r;needs.a[i]=r;}
  for(auto const& z:S){
   if(!hi(z.x)||hi(z.x)>hi(mask)||lo(z.x)>lo(mask))continue;
   for(auto [y,p]:z.variants){
    cmp++;
    if(y&~mask)continue;
    fits++;
    auto f=cp(z.cap,p),g=cp(z.advanced,p);
    if(!robust(needs,f))continue; // needs store complements of lower demands
    possible++;
    bool adv=robust(needs,g); if(adv)inh++;
    out<<hex<<mask<<" "<<y<<" ";
    for(auto a:needs.a)out<<unsigned(a)<<" ";
    for(auto a:f.a)out<<unsigned(a)<<" ";
    out<<dec<<adv<<endl;
   }
  }
  tested++;
 }
 cerr<<"DONE modes "<<tested<<" checks "<<cmp<<" anchor-inclusive "<<fits<<" cutpossible "<<possible<<" inherited "<<inh<<endl;
}
