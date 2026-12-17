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
 vector<int> order;for(int i=0;i<P.size();i++)order.push_back(i);
 vector<int> width;for(auto r:P)width.push_back(r.f.size());
 sort(order.begin(),order.end(),[&](int i,int j){return pair{width[i],i}<pair{width[j],j};});
 vector<Root> idx;unordered_map<F,Cit,Hash> norm;
 uint64_t subsetprobes=0,retained=0,rows=0;
 auto normalize=[&](F m){
  auto w=norm.find(m);if(w!=norm.end())return w->second;
  F z=m;for(int p=1;p<120;p++)z=min(z,fastPerm(m,p));
  int k=idx.size();int size=z.size();Root r{z,{}};
  for(int i:order){
   if(width[i]>size)break;++subsetprobes;
   if(subGB(P[i].f,z))r.candidates.push_back(i);
  }
  idx.push_back(move(r));
  for(int p=0;p<120;p++)norm.emplace(fastPerm(z,p),Cit{k,ip[p]});
  return norm.at(m);
 };
 uint64_t shape[4096]{},potential[4096]{},color=0;
 int s;U a,b,t;F m;C req;
 while(root>>dec>>s>>hex>>t>>a>>b){
  for(auto&u:m.b)if(!(root>>u))return 5;
  for(auto&u:req.a){int z;if(!(root>>z)||z<1||z>=18)return 5;u=z;}
  if(s<0||s>=4096)return 6;++rows;++shape[s];
  auto z=normalize(m);auto d=cp(req,z.p);
  for(int i:idx[z.i].candidates){
   ++color;
   if(!meetGB(P[i].c,d))continue;
   auto h=fastPerm(P[i].f,ip[z.p]);auto j=ids.at(h);
   if(P[j].c.a!=cp(P[i].c,ip[z.p]).a)return 7;
   if(!subGB(h,m)||!meetGB(P[j].c,req))return 8;
   ++potential[s];++retained;
   out<<dec<<s<<" "<<hex<<t<<" "<<a<<" "<<b;
   for(U u:h.b)out<<" "<<u;
   for(auto u:P[j].c.a)out<<" "<<unsigned(u);
   out<<endl;
  }
 }
 for(int i:{505,506,947,1261,1262,1276,1451,1465,3151,3166,3215,3229})cout<<"shape "<<i<<" roots "<<shape[i]<<" coarse exact thin candidates "<<potential[i]<<endl;
 cout<<"thin canonical roots "<<idx.size()<<" literal orbit keys "<<norm.size()<<" rows "<<rows<<" P "<<P.size()<<" exact subset probes "<<subsetprobes<<" color "<<color<<" retained "<<retained<<endl;
}
