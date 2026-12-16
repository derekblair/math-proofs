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
struct State{F f;C c; vector<pair<F,int>> orbit; vector<F> rm_orbit; vector<int> stabilizer;};
vector<State> thin,birth;
unordered_map<F,Ref,Hash> th,bi;
vector<State> &collection(bool r){return r?birth:thin;}
unordered_map<F,Ref,Hash> &dictionary(bool r){return r?bi:th;}
Ref insert(F f,bool r){
 auto &d=dictionary(r);auto &s=collection(r);
 if(auto it=d.find(f);it!=d.end())return it->second;
 F c=f;for(int i=1;i<120;i++)c=min(c,tr(f,pl[i]));
 int idx=s.size();State q{c};
 for(int i=0;i<120;i++){
  auto h=tr(c,pl[i]);
  if(h==c)q.stabilizer.push_back(i);
  if(d.emplace(h,Ref{idx,ip[i]}).second){q.orbit.emplace_back(h,i);q.rm_orbit.push_back(tr(h,rm));}
 }
 s.push_back(move(q));return d.at(f);
}
bool update(Ref t,C c,bool r){
 auto &a=collection(r)[t.i];
 c=cp(c,t.p);
 bool ch=false;for(int j:a.stabilizer)ch|=raise(a.c,cp(c,j));return ch;
}
bool meet(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&b.b[i])return true;return false;}
F translated(F a,int x){
 F b;
 for(int p=0;p<16;p++){
  int j=p^(x>>4);b.b[j/4]|=U(xs[x&15][row(a,p)])<<(16*(j%4));
 }
 return b;
}
bool allFour(F a,F b){
 if(a.size()*b.size()<64)return false;
 F d=conv(a,b);
 for(unsigned i=1;i<16;i++)if(popcount(i)<=2){
  auto e=d;e.add(translated(d,i));e.add(translated(e,16*i));
  if(e!=full)return false;
 }
 return true;
}
int main(int argc,char **argv){
 init();initC();
 if(argc<2||argc>3)return 2;
 freopen(argv[1],"r",stdin);
 vector<F> v;
 F f;
 while(cin>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3])v.push_back(f);
 sort(v.begin(),v.end(),[](auto a,auto b){int x=a.size(),y=b.size();return x!=y?x<y:a<b;});
 for(auto f:v)insert(f,false);
 F seed;seed.set(0);C c;for(int m=0;m<16;m++)c.a[m]=idC(pt(0,1));
 update(th.at(seed),c,false);
 size_t tries=0;
 for(int l=0;l<thin.size();){
  int e=l+1;while(e<thin.size()&&thin[e].f.size()==thin[l].f.size())e++;
  int rounds=0;
  struct T {int i,j,p,to,pc;bool r;};
  vector<T> ts;
  for(int i=l;i<e;i++) {auto L=tr(thin[i].f,lm);
   for(int j=0;j<=i;j++) {
   if(thin[i].f.size()+thin[j].f.size()>256){
    tries+=thin[j].orbit.size();continue;
   }
   for(int yi=0;yi<thin[j].orbit.size();yi++){
    int p=thin[j].orbit[yi].second;
    F z=conv(L,thin[j].rm_orbit[yi]);
    if(z!=full)z.add(tr(z,tau));tries++;
    if(z==full||pairStab(z))continue;
    bool r=rich(z)!=0;
    Ref to;
    if(r)to=insert(z,true);
    else {
     auto q=th.find(z);
     if(q==th.end()){cerr<<"missing thin closure"<<endl;return 3;}
     to=q->second;
    }
    ts.push_back(T{i,j,p,to.i,to.p,r});
   }
  }
  }
  bool again;
  do{
   again=false;rounds++;
   for(auto t:ts){
    auto out=fork(thin[t.i].c,cp(thin[t.j].c,t.p));
    bool ch=update({t.to,t.pc},out,t.r);
    if(ch&&!t.r&&t.to<e)again=true;
   }
  }while(again);
  cerr<<"size "<<thin[l].f.size()<<" canonical "<<e-l<<" transitions "<<ts.size()<<" cut rounds "<<rounds<<" birth "<<birth.size()<<" total joins "<<tries<<endl;
  l=e;
 }
 ofstream dump; if(argc==3){dump.open(argv[2]);if(!dump)return 4;}

 size_t robustPairs=0, nonfull=0, holePal=0, allowed=0, forbidden=0;
 vector<State> s=thin;s.insert(s.end(),birth.begin(),birth.end());
 vector<int> card,flags;
 vector<vector<C>> cuts(s.size());
 auto horizontal=[](F f){
  for(int v=0;v<16;v++){
   bool yes=true;for(int p=0;p<16;p++)if(!f.has(16*p+v)){yes=false;break;}
   if(yes)return true;
  }return false;
 };
 for(int i=0;i<s.size();i++){
  card.push_back(s[i].f.size());
  bool r=i>=thin.size();flags.push_back(r+int(r&&horizontal(s[i].f)));
  cuts[i].reserve(s[i].orbit.size());
  for(auto [y,p]:s[i].orbit)cuts[i].push_back(cp(s[i].c,p));
 }
 vector<int> order(s.size());for(int i=0;i<order.size();i++)order[i]=i;
 sort(order.begin(),order.end(),[&](int i,int j){return card[i]<card[j];});
 for(int i=0;i<s.size();i++){
  auto x=s[i].f;
  for(int j:order){
   if(card[i]+card[j]>256)break;
   if(j>i)continue;
   if(flags[i]&&flags[j]&&(flags[i]==2||flags[j]==2))continue;
   bool allowedType=(flags[i]&&!flags[j]&&card[i]>128&&card[j]<=8)||
                    (flags[j]&&!flags[i]&&card[j]>128&&card[i]<=8);
   for(int z=0;z<s[j].orbit.size();z++){
    if(!robust(s[i].c,cuts[j][z]))continue;
    robustPairs++;
    auto [y,p]=s[j].orbit[z];
    F d=conv(x,y);
    if(d==full)continue;nonfull++;
    F dPal=d;dPal.add(tr(d,lm));dPal.add(tr(d,rm));
    if(dPal==full)continue;holePal++;
    bool projOk=true;
    for(unsigned v=1;v<16;v++)if(popcount(v)<=2){
      auto e=d;e.add(translated(d,v));e.add(translated(e,16*v));
      if(e!=full){projOk=false;break;}
    }
    if(!projOk)continue;
    if(allowedType){allowed++;}
    else{
      forbidden++;
      if(forbidden<=20)cerr<<"outside envelope "<<i<<" "<<j<<" perm "<<p<<" sizes "<<card[i]<<" "<<card[j]<<" rich "<<flags[i]<<" "<<flags[j]<<" pal holes "<<256-dPal.size()<<endl;
    }
    if(dump){
     dump<<hex;
     for(auto w:x.b)dump<<w<<" ";
     for(auto w:y.b)dump<<w<<" ";
     for(auto w:dPal.b)dump<<~w<<" ";
     for(auto ff:s[i].c.a)dump<<unsigned(ff)<<" ";
     for(auto ff:cuts[j][z].a)dump<<unsigned(ff)<<" ";
     dump<<dec<<"\n";
    }
   }
  }
  if(i%2000==0)cerr<<"terminal "<<i<<"/"<<s.size()<<" robust "<<robustPairs<<" nonfull "<<nonfull<<" missing palette "<<holePal<<" allowed "<<allowed<<" outside "<<forbidden<<endl;
 }
 cerr<<"FINISHED relative thin "<<thin.size()<<" birth "<<birth.size()<<" joins "<<tries<<" robust "<<robustPairs<<" nonfull "<<nonfull<<" missing palette "<<holePal<<" allowed "<<allowed<<" outside "<<forbidden<<endl;
}
