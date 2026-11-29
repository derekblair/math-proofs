#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <unordered_set>
#include <set>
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

using Bcuts=array<uint8_t,8>;
F choose_nonzero[5],choose_zero[5];
int projection[5][256],Map5[5][8];
int PV4[24][4],MP4[24][16],CP4[24][64],Inv4[24];
void initEndpoint(){
 array<int,4>b{0,1,2,3};int t=0;
 do{
  for(int i=0;i<4;i++)PV4[t][i]=b[i];
  for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)MP4[t][m]|=1<<b[i];
  for(int z=0;z<64;z++){
   int p=z>>3,v=z&7;
   p|=(popcount(unsigned(p))&1)<<3;
   v|=(1^(popcount(unsigned(v))&1))<<3;
   CP4[t][z]=8*(MP4[t][p]&7)+(MP4[t][v]&7);
  }
  t++;
 }while(next_permutation(b.begin(),b.end()));
 for(int i=0;i<24;i++)for(int j=0;j<24;j++){
  bool good=true;for(int k=0;k<4;k++)good&=PV4[i][PV4[j][k]]==k;
  if(good)Inv4[i]=j;
 }
 for(int w=0;w<5;w++){
  int ps[4],i=0;for(int k=0;k<5;k++)if(k!=w)ps[i++]=k;
  for(int m=0;m<8;m++)for(int k=0;k<3;k++)if(m>>k&1)Map5[w][m]|=1<<ps[k];
  for(int x=0;x<256;x++){
   int p=x>>4,v=x&15;
   p|=(popcount(unsigned(p))&1)<<4;
   v|=(1^(popcount(unsigned(v))&1))<<4;
   if((p|v)>>w&1){projection[w][x]=-1;choose_nonzero[w].set(x);continue;}
   choose_zero[w].set(x);
   int z=0;
   for(int k=0;k<3;k++){
    z|=(p>>ps[k]&1)<<(k+3);
    z|=(v>>ps[k]&1)<<k;
   }
   projection[w][x]=z;
  }
 }
}
bool meet(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&b.b[i])return true;return false;}
int support(F f){
 int z=0;for(int w=0;w<5;w++)if(meet(f,choose_nonzero[w]))z|=1<<w;
 return z;
}
U project(F f,int w){
 for(int i=0;i<4;i++)f.b[i]&=choose_zero[w].b[i];
 int n=f.size();
 if(n<8||n>56)return 0;
 U z=0;
 each(f,[&](int a){z|=U(1)<<projection[w][a];});
 return z;
}
enum FourRich { FOUR_THIN, FOUR_HAS_H, FOUR_V_ONLY };
FourRich rich4(U z){
 constexpr U mask=0x0101010101010101ull;
 // Fix v (column index) and vary p: complete H.
 for(int v=0;v<8;v++)if((z>>v&mask)==mask)return FOUR_HAS_H;
 // Fix p (word index) and vary v: complete V; no H already.
 for(int p=0;p<8;p++)if((z>>(8*p)&255)==255)return FOUR_V_ONLY;
 return FOUR_THIN;
}
bool hasHorizontal(F f){
 for(int v=0;v<16;v++){
  bool yes=true;
  for(int p=0;p<16;p++)if(!f.has(16*p+v)){yes=false;break;}
  if(yes)return true;
 }
 return false;
}
bool pure4(U z){
 if(popcount(z)%4)return false;
 for(unsigned g=1;g<8;g++)if(popcount(g)<=2){
  bool stable=true;
  for(U q=z;q;q&=q-1){int a=countr_zero(q);
   if(!(z>>(a^g)&1)||!(z>>(a^(8*g))&1)){stable=false;break;}
  }
  if(stable)return true;
 }
 return false;
}
int get(C c,int m){return m<16?c.a[m]:swapped[c.a[31^m]];}
bool has4c(int j){return bool(masks[j]&(31u<<20));}
int minPairs[18][18];
void buildMin(){
 for(int i=0;i<18;i++)for(int j=0;j<18;j++){
  unsigned w=0;
  eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){w|=pt(min(a,c),min(b,d));});});
  minPairs[i][j]=idC(canonC(w));
 }
}
Bcuts projectCuts(C c,int w){
 Bcuts q{};
 for(int m=0;m<8;m++){
  int k=Map5[w][m];q[m]=minPairs[get(c,k)][get(c,k|1<<w)];
 }
 return q;
}
U tr4(U z,int p){
 U w=0;
 for(;z;z&=z-1)w|=U(1)<<CP4[p][countr_zero(z)];
 return w;
}
Bcuts cp4(Bcuts c,int p){
 Bcuts d{};
 for(int m=0;m<8;m++){
  int z=MP4[p][m];
  if(z<8)d[z]=c[m];else d[15^z]=swapped[c[m]];
 }
 return d;
}
struct B{U f;Bcuts c;vector<int> stab;};
vector<B> book;
unordered_map<U,pair<int,int>> mBook;
unordered_set<U> discard4;
void register4(U z,C c,int w){
 if(discard4.contains(z))return;
 if(rich4(z)!=FOUR_V_ONLY||pure4(z)){discard4.insert(z);return;}
 auto it=mBook.find(z);
 if(it==mBook.end()){
  U a=z;for(int p=1;p<24;p++)a=min(a,tr4(z,p));
  B b{a,{},{}};int k=book.size();
  for(int p=0;p<24;p++){
   auto s=tr4(a,p);
   mBook.emplace(s,make_pair(k,Inv4[p]));
   if(s==a)b.stab.push_back(p);
  }
  book.push_back(move(b));it=mBook.find(z);
 }
 auto [i,p]=it->second;
 auto &b=book[i];auto k=cp4(projectCuts(c,w),p);
 for(int a:b.stab){auto j=cp4(k,a);for(int m=0;m<8;m++)b.c[m]=mergeC[b.c[m]][j[m]];}
}
struct Variant{F r;C cuts;int supp;};
struct Ord{F f;C cuts;int supp;vector<Variant> V;};
vector<Ord> thin,vertical;
size_t rawPairs=0,eligible=0,acceptedSlices=0;
void productEndpoint(F L,int su,C a,Variant const& b){
 rawPairs++;
 int w=su&b.supp;
 if((su|b.supp)!=31||!w)return;
 int ok=0;
 for(int k=0;k<5;k++)if(w>>k&1&&has4c(product[get(a,1<<k)][get(b.cuts,1<<k)]))ok|=1<<k;
 if(!ok)return;
 eligible++;
 F z=conv(L,b.r);if(z==full)return;
 z.add(tr(z,tau));if(z==full||pairStab(z))return;
 C c=fork(a,b.cuts);
 for(int k=0;k<5;k++)if(ok>>k&1){
  U y=project(z,k);
  if(y){register4(y,c,k);acceptedSlices++;}
 }
}
struct Cap{U f;array<uint8_t,16> c;};
vector<Cap> readcaps(char const* file){
 ifstream f(file);vector<Cap> V;
 uint64_t a;string c;
 while(f>>hex>>a>>c){
  if(c.size()!=16)abort();
  U z=0;
  for(int i=0;i<64;i++)if(a>>i&1){
   int p=0,v=0;
   for(int j=0;j<3;j++){p|=(i>>(2*j+1)&1)<<j;v|=(i>>(2*j)&1)<<j;}
   z|=1ull<<(8*p+v);
  }
  set<pair<U,array<uint8_t,16>>> S;
  for(int t=0;t<24;t++){
   array<uint8_t,16> q{};
   for(int m=0;m<16;m++)q[MP4[t][m]]=c[m]-'0';
   if(S.emplace(tr4(z,t),q).second)V.push_back({tr4(z,t),q});
  }
 }
 return V;
}
bool dominated(B const&s,vector<Cap> const&C){
 array<int,16> m{};
 for(int j=0;j<8;j++)eachPair(masks[s.c[j]],[&](int a,int b){m[j]=max(m[j],a);m[15^j]=max(m[15^j],b);});
 for(auto const& cap:C){
  if(cap.f&~s.f)continue;
  bool good=true;
  for(int i=0;i<16;i++)if(cap.c[i]<m[i]){good=false;break;}
  if(good)return true;
 }
 return false;
}

int loadmask(F f,int w){
 int z=0;each(f,[&](int x){
  int p=x>>4,v=x&15;
  p|=(popcount(unsigned(p))&1)<<4;
  v|=(1^(popcount(unsigned(v))&1))<<4;
  z|=1<<(2*(p>>w&1)+(v>>w&1));
 });return z;
}
int anchors(F f,int w){
 int z=0;
 for(int v=0;v<16;v++){
  bool full=true;for(int p=0;p<16;p++)full&=f.has(16*p+v);
  int v5=v|((1^(popcount(unsigned(v))&1))<<4);
  if(full)z|=1<<(v5>>w&1);
 }
 for(int p=0;p<16;p++)if(row(f,p)==65535){
  int p5=p|((popcount(unsigned(p))&1)<<4);
  z|=4<<(p5>>w&1);
 }
 return z;
}
C monoCuts(int w){
 C c;for(int m=0;m<16;m++)c.a[m]=idC(pt(m>>w&1,1^(m>>w&1)));
 return c;
}
F mono(int w){F f;f.set(w==4?0:1<<w);return f;}
struct Keyed {F f;C c;};
struct Hstore {
 unordered_map<F,int,Hash> ix;
 vector<Keyed> v;
 void add(F f,C c){
  auto [it,n]=ix.try_emplace(f,v.size());
  if(n)v.push_back({f,c});else raise(v[it->second].c,c);
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();initC();initEndpoint();buildMin();
 ifstream f(argv[1]);F a;C c;
 vector<Keyed> placed[3]; // thin, vertical-only, horizontal or both
 unordered_set<F,Hash> hist;
 for(;f>>hex>>a.b[0]>>a.b[1]>>a.b[2]>>a.b[3];){
  for(int i=0;i<16;i++){int j;if(!(f>>j)||j<0||j>=18)return 3;c.a[i]=j;}
  int r=rich(a);int idx=r?(hasHorizontal(a)?2:1):0;
  Ord o{a,c,support(a),{}};
  hist.clear();
  for(int p=0;p<120;p++){
   auto b=tr(a,pl[p]);
   if(hist.insert(b).second){
    auto cb=cp(c,p);auto su=support(b);
    o.V.push_back({tr(b,rm),cb,su});
    placed[idx].push_back({b,cb});
   }
  }
  if(idx==0)thin.push_back(move(o));
  if(idx==1)vertical.push_back(move(o));
 }
 F W=mono(0);C CW=monoCuts(0);
 Hstore H0,H1;
 vector<int> fix;for(int p=0;p<120;p++)if(pm[p][1]==1)fix.push_back(p);
 auto can0=[&](F f){F g=f;for(int p:fix)g=min(g,tr(f,pl[p]));return g;};
 unordered_map<F,pair<F,vector<int>>,Hash> cn;
 auto keep=[&](F f,C c){
  auto h=anchors(f,0);
  if(h!=1&&h!=2&&h!=6)return;
  auto it=cn.find(f);
  if(it==cn.end()){
    F g=can0(f);vector<int>s;
    for(int p:fix)if(tr(f,pl[p])==g)s.push_back(p);
    it=cn.emplace(f,make_pair(g,move(s))).first;
  }
  for(int p:it->second.second)(h==1?H0:H1).add(it->second.first,cp(c,p));
 };
 for(auto const&a:placed[2])keep(a.f,a.c);
 vector<Keyed> absent;Hstore BC;
 for(auto const&a:placed[0])if(loadmask(a.f,0)==1){
  absent.push_back(a);BC.add(combine(a.f,W),fork(a.c,CW));
 }
 size_t nx=0,ny=0;
 for(auto const&a:placed[1]){
  if(can0(a.f)!=a.f)continue;
  keep(combine(a.f,W),fork(a.c,CW));
  for(auto const& b:absent){auto z=combine(a.f,b.f);if(z!=full)keep(z,fork(a.c,b.c));}
  if(++nx%1000==0)cerr<<"vertical subtree "<<nx<<" H0 "<<H0.v.size()<<" H1 "<<H1.v.size()<<" absent "<<absent.size()<<endl;
 }
 cerr<<"initial H0 "<<H0.v.size()<<" H1 "<<H1.v.size()<<" BC "<<BC.v.size()<<" absent "<<absent.size()<<endl;
 auto extra=H1.v;
 for(auto const&a:extra){
   F z=a.f;C cz=a.c;
   for(int j=0;j<2;j++){
    z=combine(z,W);cz=fork(cz,CW);auto h=anchors(z,0);
    if(h==2||h==6)keep(z,cz);
   }
 }
 cerr<<"complete H1 "<<H1.v.size()<<endl;
 for(auto const&a:H0.v)for(auto const&b:BC.v)
  productEndpoint(tr(a.f,lm),support(a.f),a.c,{tr(b.f,rm),b.c,support(b.f)});
 for(auto const&a:H1.v)productEndpoint(tr(a.f,lm),support(a.f),a.c,{tr(W,rm),CW,1});
 cerr<<"rich-derived endpoint classes "<<book.size()<<" products "<<rawPairs<<endl;
 for(auto const&A:vertical){
  auto L=tr(A.f,lm);
  for(int w=0;w<5;w++)productEndpoint(L,A.supp,A.cuts,{tr(mono(w),rm),monoCuts(w),1<<w});
 }
 cerr<<"with vertical+mono endpoint classes "<<book.size()<<endl;
 for(int i=0;i<thin.size();i++){
  auto const&A=thin[i];auto L=tr(A.f,lm);int n=A.f.size();
  for(int j=0;j<=i;j++){
   auto const&B=thin[j];if(n+B.f.size()>256)continue;
   for(auto const &b:B.V)productEndpoint(L,A.supp,A.cuts,b);
  }
  if(i%100==0)cerr<<"processed "<<i<<" raw "<<rawPairs<<" eligible "<<eligible<<" slices "<<acceptedSlices<<" state "<<book.size()<<endl;
 }
 ofstream out(argv[3]);
 for(auto const&b:book){
  out<<hex<<b.f;for(auto x:b.c)out<<" "<<unsigned(x);out<<dec<<"\n";
 }
 size_t dis=0,rob=0;
 for(int i=0;i<book.size();i++)for(int j=0;j<=i;j++)for(int p=0;p<24;p++){
  auto const&a=book[i];auto const&b=book[j];
  if(a.f&tr4(b.f,p))continue;
  dis++;
  auto cb=cp4(b.c,p);bool good=true;
  for(int k=1;k<8;k++)good&=ok[a.c[k]][cb[k]];
  if(good){rob++;cout<<hex<<a.f<<" "<<tr4(b.f,p)<<dec<<endl;}
 }
 cerr<<"FINISHED raw "<<rawPairs<<" eligible "<<eligible<<" slices "<<acceptedSlices<<" canonical "<<book.size()<<" disjoint "<<dis<<" relaxed robust "<<rob<<endl;
}
