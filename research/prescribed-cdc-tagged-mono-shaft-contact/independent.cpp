#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using H=uint16_t;using U=uint64_t;
using Set=array<H,16>;
using Type=array<Set,2>;
using Map=array<int,256>;
H X[16][65536];
int permute[6][4],inv[6][4];
Map rot[6];
int l,r,t;
int width(Set const&z){int n=0;for(H u:z)n+=popcount(u);return n;}
void point(Set&z,int n){z[n>>4]|=1<<(n&15);}
template<class F>void each(Set const&a,F f){
 for(int i=0;i<16;i++)for(H w=a[i];w;w&=w-1)f(16*i+countr_zero(w));
}
Set relabel(Set const&z,Map const&f){Set b{};each(z,[&](int x){point(b,f[x]);});return b;}
Set setOR(Set a,Set const&b){for(int i=0;i<16;i++)a[i]|=b[i];return a;}
Set sumSet(Set const&a,Set const&b){
 if(width(a)>width(b))return sumSet(b,a);
 Set z{};each(a,[&](int x){for(int j=0;j<16;j++)z[j^(x>>4)]|=X[x&15][b[j]];});return z;
}
Set leaf(int m){Set z{};point(z,(1<<m)&15);return z;}
Type tagleaf(){return Type{Set{},leaf(0)};}
Type fork(Type const&a,Set const&uL,Set const&uR){
 Type P{};
 array<Set,4> D{};D[1]=a[0];D[2]=a[1];D[3]=relabel(a[1],rot[t]);
 for(int b=1;b<3;b++){
  auto x=sumSet(relabel(D[inv[l][b]],rot[l]),uR),y=sumSet(relabel(D[inv[r][b]],rot[r]),uL);
  P[b-1]=setOR(x,y);
 }
 return P;
}
bool sub(Type const&q,Type const&z) {
 for(int k=0;k<2;k++)for(int j=0;j<16;j++)if(q[k][j]&~z[k][j])return false;
 return true;
}
vector<Map> markPerms(bool fixed) {
 vector<Map> Q;
 array<int,5>P{0,1,2,3,4};do{
  if(fixed&&P[0]!=0)continue;
  Map f{};
  for(int q=0;q<256;q++){
   int p=q>>4,v=q&15;
   p|=(popcount(unsigned(p))&1)<<4;v|=(1^(popcount(unsigned(v))&1))<<4;
   int x=0,y=0;
   for(int i=0;i<5;i++){x|=(p>>i&1)<<P[i];y|=(v>>i&1)<<P[i];}
   f[q]=16*(x&15)+(y&15);
  }
  Q.push_back(f);
 }while(next_permutation(P.begin(),P.end()));return Q;
}
Set read(std::ifstream &f){
 Set z{};for(int q=0;q<4;q++){
  U u;assert(f>>hex>>u);for(int j=0;j<4;j++)z[4*q+j]=u>>(16*j);
 }return z;
}
int pa;
pair<Type,int> eval(string const&w){
 if(w[pa]=='t'){pa++;return {tagleaf(),1};}
 assert(w[pa++]=='(');
 pair<Type,int> a;int m;
 if(w[pa]=='('||w[pa]=='t'){
  a=eval(w);assert(w[pa++]==',');m=w[pa++]-'0';
 }else{
  m=w[pa++]-'0';assert(w[pa++]==',');a=eval(w);
 }
 assert(w[pa++]==')'&&m>=0&&m<5);
 return {fork(a.first,relabel(leaf(m),rot[l]),relabel(leaf(m),rot[r])),a.second|(1<<m)};
}
int main(int argc,char**argv){
 assert(argc==3);
 for(int d=0;d<16;d++)for(int w=1;w<65536;w++)
  X[d][w]=X[d][w&(w-1)]|(1<<(countr_zero(unsigned(w))^d));
 array<int,4>P{0,1,2,3};int k=0;do{
  if(P==array<int,4>{0,2,1,3})l=k;
  if(P==array<int,4>{0,3,1,2})r=k;
  if(P==array<int,4>{0,1,3,2})t=k;
  for(int c=0;c<4;c++)permute[k][c]=P[c],inv[k][P[c]]=c;
  for(int q=0;q<256;q++){
   int out=0;
   for(int i=0;i<4;i++){
    int c=2*(q>>(4+i)&1)+(q>>i&1),d=P[c];
    out|=((d&1)<<i)|((d>>1)<<(4+i));
   }
   rot[k][q]=out;
  }
  ++k;
 }while(next_permutation(P.begin()+1,P.end()));
 auto G=markPerms(true),S=markPerms(false);
 struct Rec{Type a;int sup;};
 vector<Rec> C;
 set<Type> cover[32];
 ifstream f(argv[1]),raw(argv[2]);int m,n,o;string w;
 while(f.peek()!=EOF){
  f>>ws;if(f.peek()==EOF)break;
  Type p{read(f),read(f)};
  assert(f>>dec>>m>>o>>w);
  pa=0;auto lit=eval(w);
  assert(pa==w.size()&&p==lit.first&&m==lit.second);
  set<Type> orb;
  for(auto const&g:G)orb.insert({relabel(p[0],g),relabel(p[1],g)});
  assert(int(orb.size())==o);
  for(auto const&q:orb) {
   // Recover support from B-mode sumSet A-mode; leaf B always nonempty,
   // and their union is the ordinary profile since a color cannot equal A and B.
   int h=0;
   for(auto &u:q)each(u,[&](int z){int p=z>>4,v=z&15;h|=p|v|(((popcount(unsigned(p))&1)|(1^(popcount(unsigned(v))&1)))<<4);});
   cover[h].insert(q);
  }
  C.push_back({p,m});
 }
 assert(C.size()==427&&cover[1].contains(tagleaf()));
 int joins=0,absorbed=0;
 for(auto&a:C)for(int j=0;j<5;j++){
  auto q=fork(a.a,relabel(leaf(j),rot[l]),relabel(leaf(j),rot[r]));
  ++joins;
  if(width(q[0])>=99&&width(q[1])>=99){++absorbed;continue;}
  bool ok=false;for(auto const&p:cover[a.sup|(1<<j)])if(sub(p,q)){ok=true;break;}
  assert(ok);
 }
 set<Set> Q;
 while(raw>>dec>>m>>n>>o){
  auto s=read(raw);if(m==31)for(auto const&g:S)Q.insert(relabel(s,g));
 }
 assert(Q.size()==38505);
 vector<array<Set,2>> K;for(auto&s:Q)K.push_back({relabel(s,rot[l]),relabel(s,rot[r])});
 uint64_t tests=0;int low=256,fast=0,full=0;
 for(auto&a:C)if(a.sup==31){
  ++full;
  if(width(a.a[0])>=99||width(a.a[1])>=99){++fast;continue;}
  for(auto&x:K){
   auto z=fork(a.a,x[0],x[1]);++tests;low=min(low,width(z[1]));
  }
 }
 assert(joins==2135&&full==336&&tests==9664755&&low==143);
 cout<<"independent "<<joins<<" mono transitions "<<absorbed<<" absorbing, full "<<full<<" with "<<fast<<" fast, exact "<<tests<<" min "<<low<<endl;
}
