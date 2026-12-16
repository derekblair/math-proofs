#include <algorithm>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#include <unordered_set>
using namespace std;
using U=uint16_t;using M=array<U,16>;using Act=array<int,256>;
using UU=uint64_t;
U shiftTab[16][65536];
Act L,R,T;
void setbit(M&a,int x){a[x>>4]|=1U<<(x&15);}
template<class Fn>void each(M const&a,Fn f){for(int i=0;i<16;i++)for(U w=a[i];w;w&=w-1)f(16*i+countr_zero(w));}
int count(M const&a){int x=0;for(U w:a)x+=popcount(w);return x;}
int support(M const&a){int z=0;each(a,[&](int x){int p=x>>4,v=x&15;z|=p|v|(((popcount(unsigned(p))&1)|(1^(popcount(unsigned(v))&1)))<<4);});return z;}
M act(M const&a,Act const&f){M b{};each(a,[&](int x){setbit(b,f[x]);});return b;}
M sum(M const&a,M const&b){
 M z{};each(a,[&](int x){
  for(int i=0;i<16;i++)z[i^(x>>4)]|=shiftTab[x&15][b[i]];
 });return z;
}
M join(M const&a,M const&b){
 M z=sum(a,b);
 for(int i=0;i<16;i++)z[i]|=shiftTab[i][z[i]];
 return z;
}
bool subset(M const&a,M const&b){for(int i=0;i<16;i++)if(a[i]&~b[i])return false;return true;}
bool pure(M const&a){
 if(count(a)%4)return false;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  int d=((1<<i)^(1<<j))&15;bool ok=true;
  for(int u=0;u<16;u++)if(a[u]!=a[u^d]||a[u]!=shiftTab[d][a[u]]){ok=false;break;}
  if(ok)return true;
 }
 return false;
}
struct Hash{size_t operator()(M const&a)const{UU x=17;for(U b:a)x=(x^b)*0x9e3779b97f4a7c15ULL;return x^(x>>31);}};
int pos;
M literal(string const&s){
 if(s[pos]!='('){
  assert('0'<=s[pos]&&s[pos]<='4');
  M x{};setbit(x,(1<<(s[pos++]-'0'))&15);return x;
 }
 pos++;M a=literal(s);assert(s[pos++]==',');M b=literal(s);assert(s[pos++]==')');
 // Literal individual points through the two palettes, independently of bitmap shifts.
 M z{};each(a,[&](int x){each(b,[&](int y){setbit(z,L[x]^R[y]);setbit(z,R[x]^L[y]);});});
 return z;
}
int main(int argc,char**argv){
 assert(argc==3);
 for(int x=0;x<16;x++)for(int w=1;w<65536;w++)
  shiftTab[x][w]=shiftTab[x][w&(w-1)]|(1U<<(countr_zero(unsigned(w))^x));
 for(int i=0;i<256;i++){int p=i>>4,v=i&15;L[i]=16*v+p;R[i]=16*v+(p^v);T[i]=16*p+(p^v);}
 vector<Act> perms;
 array<int,5>p{};iota(p.begin(),p.end(),0);do{
  Act h{};for(int i=0;i<256;i++){
   int x=i>>4,y=i&15;x|=(popcount(unsigned(x))&1)<<4;y|=(1^(popcount(unsigned(y))&1))<<4;
   int a=0,b=0;for(int j=0;j<5;j++){a|=(x>>j&1)<<p[j];b|=(y>>j&1)<<p[j];}h[i]=16*(a&15)+(b&15);
  }perms.push_back(h);
 }while(next_permutation(p.begin(),p.end()));
 struct V{M x,r;int s;};
 struct A{M x,l;int s;vector<V> O;};
 vector<A>S;vector<M> allow[32];unordered_set<M,Hash> all;
 ifstream in(argv[1]),tr(argv[2]);int s,n,o;array<UU,4> words;string line;
 for(;in>>dec>>s>>n>>o;){
  for(auto &w:words)assert(in>>hex>>w);
  M a{};for(int i=0;i<16;i++)a[i]=words[i>>2]>>(16*(i&3));
  assert(s==support(a)&&n==count(a)&&!pure(a));assert(tr>>line);
  pos=0;assert(literal(line)==a&&pos==line.size());
  set<M> orbit;for(auto &f:perms)orbit.insert(act(a,f));
  assert(orbit.size()==o);
  A t{a,act(a,L),s,{}};
  for(auto &a:orbit){assert(all.insert(a).second);int m=support(a);allow[m].push_back(a);t.O.push_back({a,act(a,R),m});}
  S.push_back(move(t));
 }
 assert(S.size()==355);
 for(int i=0;i<5;i++){M x{};setbit(x,(1<<i)&15);assert(all.contains(x));}
 for(auto&b:allow)sort(b.begin(),b.end(),[](auto&a,auto&b){return count(a)<count(b);});
 unordered_set<M,Hash> visited;
 UU calls=0,period=0,covered=0,terminal=0; vector<bool> active(S.size());
 int ms=256,mf=256,m=1024,bad=0;
 for(int i=0;i<S.size();i++)for(int j=i;j<S.size();j++)for(auto const&b:S[j].O){
  ++calls;auto const&a=S[i];
  M x=join(a.l,b.r);
  if(visited.insert(x).second){
   if(pure(x))period++; // Diagnostic only: every such output is also checked below.
   {
    bool ok=false;
    for(auto const&y:allow[a.s|b.s])if(subset(y,x)){ok=true;break;}
    assert(ok);++covered;
   }
  }
  if(a.s==31&&b.s==31){
   ++terminal;int f=count(x),s=count(sum(a.x,b.x)),c=3*f+s;
   ms=min(ms,s);mf=min(mf,f);m=min(m,c);
   if(f<256){++bad;active[i]=active[j]=true;}
  }
 }
 cout<<"proper-five physical 355 validated, "<<all.size()<<" labelled; exact closure "<<calls
     <<" joins, "<<period<<" unique periodic outputs among "<<covered<<" unique covered outputs\n";
 cout<<"five full/full terminal "<<terminal<<" pairs min oriented same-stem sum "<<ms<<" five-fork "<<mf
    <<" exact six width "<<m<< " projected nonfull "<<bad<<endl;
 assert(count(active.begin(),active.end(),true)==184);
 for(int i=0,k=0;i<S.size();i++)if(S[i].s==31){if(active[i])cout<<"active "<<k<<"\n";++k;}
}
