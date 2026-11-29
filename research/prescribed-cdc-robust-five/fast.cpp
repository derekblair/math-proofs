#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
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
int pl[120][256],lm[256],rm[256],tau[256];F full{{~U(0),~U(0),~U(0),~U(0)}};
uint16_t xs[16][65536];
void init(){
 for(int d=0;d<16;d++)for(unsigned b=1;b<65536;b++) xs[d][b]=xs[d][b&(b-1)]|uint16_t(1<<(countr_zero(b)^d));
 array<int,5>P{0,1,2,3,4};int t=0;
 do{
  for(int i=0;i<256;i++){
   int p=i>>4,v=i&15,x=0,y=0;
   p|=(popcount(unsigned(p))%2)<<4;
   v|=(1^(popcount(unsigned(v))%2))<<4;
   for(int j=0;j<5;j++){x|=(p>>j&1)<<P[j];y|=(v>>j&1)<<P[j];}
   pl[t][i]=16*(x&15)+(y&15);
  }
  t++;
 }while(next_permutation(P.begin(),P.end()));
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
struct Entry{F f;vector<F> orbit;int a,b,p;};
unordered_map<F,int,Hash> ids;
vector<Entry> entries;
uint64_t pairprunes=0, tries=0, hits=0, numfull=0,richnum=0,nadd=0;
unordered_map<F,F,Hash> cache;
bool add(F f,int a,int b,int p){
 if(auto it=cache.find(f);it!=cache.end()){hits++;return false;}
 if(f==full){numfull++;return false;}
 if(pairStab(f)){pairprunes++;if(cache.size()<4000000)cache.emplace(f,f);return false;}
 if(rich(f)){richnum++;if(cache.size()<4000000)cache.emplace(f,f);return false;}
 auto g=canon(f);
 if(cache.size()<4000000)cache.emplace(f,g);
 if(ids.contains(g))return false;
 if(g.size()%4==0){
  static bool shown=false;auto st=stabs(g);
  if(!shown&&st.size()>=4){
   shown=true;cerr<<"thin dimension≥2 absent pair K: ";for(auto d:st)cerr<<hex<<d<<" ";cerr<<" profile ";for(U x:g.b)cerr<<x<<" ";cerr<<dec<<" parents "<<a<<" "<<b<<" "<<p<<endl;
  }
 }
 int k=entries.size();ids[g]=k;Entry e{g,{},a,b,p};
 for(int i=0;i<120;i++){auto h=tr(g,pl[i]);if(!cache.contains(h))cache.emplace(h,g);if(find(e.orbit.begin(),e.orbit.end(),h)==e.orbit.end()) e.orbit.push_back(h);}
 entries.push_back(move(e));
 return true;
}
int main(int argc,char**argv){
 init();F seed;seed.set(0); add(seed,-1,-1,-1); 
 int lim=argc>1?atoi(argv[1]):10000;
 for(int i=0;i<entries.size()&&i<lim;i++){
  F x=entries[i].f;
  for(int j=0;j<=i;j++){
   auto o=entries[j].orbit;int p=0;
   for(auto y:o){auto z=combine(x,y);tries++;add(z,i,j,p++);}
  }
  if(i%50==0)cerr<<i<<" / "<<entries.size()<<" tries "<<tries<<" cache "<<cache.size()<<" hits "<<hits<<" full "<<numfull<<" pruned K "<<pairprunes<<" rich "<<richnum<<endl; 
 }
 if(argc>2){freopen(argv[2],"w",stdout);for(auto e:entries){for(auto x:e.f.b)cout<<hex<<x<<" ";cout<<dec<<"\n";}}
 cout<<"total "<<entries.size()<<" tries "<<tries<<" hits "<<hits<<" pruned K "<<pairprunes<<" rich "<<richnum<<" full "<<numfull<<endl;
}
