#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"
#include <sstream>

int phi[256],verifyGB[18][18];
F eqsGB[16][4];
void initGB(){
 static int pal[]{0,3,1,2};
 for(int q=0;q<256;q++){
  int p=q>>4,v=q&15,z=0;
  for(int j=0;j<4;j++)z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1));
  phi[q]=z;
  for(int m=1;m<16;m++)eqsGB[m][2*(popcount(unsigned(p&m))&1)+(popcount(unsigned(v&m))&1)].set(q);
 }
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)
  eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){verifyGB[i][j]|=a+c>=4&&b+d>=4;});});
}
bool enoughGB(C c,F f){
 for(int m=1;m<16;m++){
  int type=0;
  for(int s=0;s<4;s++)for(int j=0;j<4;j++)if(eqsGB[m][s].b[j]&f.b[j])type|=1<<s;
  if(type<12)return false;
  if(type==15)continue;
  int p=type==12?idC(pt(1,1)):type==13?idC(pt(2,1)):idC(pt(1,2));
  if(!ok[c.a[m]][p])return false;
 }
 return true;
}
F unmatchedGB(End const&e,Part const&small){
 F f;vector<int>s;
 for(U t=small.f;t;t&=t-1)s.push_back(packed(15,countr_zero(t),true));
 for(int q=0;q<256;q++){
  bool found=false;
  for(int t:s){int z=phi[q]^t;found|=e.f[z>>6]>>(z&63)&1;}
  if(!found)f.set(q);
 }
 F g=tr(f,tau);for(int j=0;j<4;j++)f.b[j]&=g.b[j];return f;
}
C demandGB(End const&e,Part const&s){
 C c;
 for(int m=0;m<16;m++){
  unsigned r=0;int x=m<<1;
  for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1){
   int d=idC(pt(a,b));
   if((!m||ok[product[d][s.c[x&15]]][e.c[x]])&&ok[product[d][s.c[(x|1)&15]]][e.c[x|1]])r|=pt(4-a,4-b);
  }
  c.a[m]=idC(canonC(r));
 }
 return c;
}
vector<Part> capMinK(vector<Part>const&raw,int k){
 vector<Part> P;
 for(auto a:raw)if(none_of(raw.begin(),raw.end(),[&](Part b){return a.f!=b.f&&!(b.f&~a.f);}))P.push_back({a.f,{}});
 auto front=[](Part a,Part b){using T=tuple<int,U>;return T(-popcount(a.f),a.f)<T(-popcount(b.f),b.f);};
 sort(P.begin(),P.end(),front);
 for(auto a:raw){
  auto it=find_if(P.begin(),P.end(),[&](Part b){return !(b.f&~a.f);});
  if(it==P.end())abort();
  for(int m=0;m<(1<<k);m++)it->c[m]=idC(canonC(masks[it->c[m]]|masks[a.c[m]]));
 }
 for(auto a:raw){
  auto it=find_if(P.begin(),P.end(),[&](Part b){return !(b.f&~a.f);});
  if(it==P.end())abort();
  for(int m=0;m<(1<<k);m++)eachPair(masks[a.c[m]],[&](int x,int y){
   bool hit=false;eachPair(masks[it->c[m]],[&](int u,int v){hit|=x<=u&&y<=v;});if(!hit)abort();
  });
 }
 return P;
}
bool subGB(F x,F y){for(int j=0;j<4;j++)if(x.b[j]&~y.b[j])return false;return true;}
bool meetGB(C actual,C d){
 for(int m=0;m<16;m++)if(!verifyGB[actual.a[m]][d.a[m]])return false;
 return true;
}
#include "Atoms.h"

#include <set>

struct Raw{F f;C c;};
struct Root{F m;vector<int> candidates;};
struct Cit{int i,p;};
F fastPerm(F f,int p){
 if(f.size()<=128)return tr(f,pl[p]);
 for(auto&u:f.b)u=~u;
 F g=tr(f,pl[p]);for(auto&u:g.b)u=~u;return g;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initGB();
 ifstream root(argv[1]),cat(argv[2]);ofstream out(argv[3]);
 vector<Raw>P;unordered_map<F,int,Hash> ids;F f;C c;
 while(cat>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int j;if(!(cat>>j)||j<1||j>=18)return 3;c.a[m]=j;}
  if(support(f)!=31||rich(f))continue;
  for(int p=0;p<120;p++){
   auto a=fastPerm(f,p);auto [where,ok]=ids.emplace(a,P.size());
   if(ok)P.push_back({a,cp(c,p)});else raise(P[where->second].c,cp(c,p));
  }
 }
 if(P.size()!=298615)return 4;

 int adjacent[4]{-1,-1,-1,-1};
 for(int k=0;k<4;k++)for(int p=0;p<120;p++){
  bool same=true;
  for(int j=0;j<5;j++){
   int to=j==k?k+1:j==k+1?k:j;
   same&=pm[p][1<<j]==1<<to;
  }
  if(same)adjacent[k]=p;
 }
 uint64_t tests=0;
 for(auto const&r:P)for(int p:adjacent){
  if(p<0)return 9;
  auto lookup=ids.find(fastPerm(r.f,p));
  if(lookup==ids.end()||P[lookup->second].c.a!=cp(r.c,p).a)return 10;
  ++tests;
 }
 cout<<"exact labelled thin cap adjacent-transposition check "<<tests<<" rows "<<P.size()<<endl;
}
