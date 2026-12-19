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
#include "CutLookup.h"

int main(int argc,char**argv){
 if(argc!=4&&argc!=5)return 2;init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 P[4]=capMinK(P[4],4);P[3]=capMinK(P[3],3);
 if(P[4].size()!=201)return 4;
 unordered_map<F,C,Hash> richTargets;
 unordered_set<F,Hash> masksThin;ofstream thin(argv[2]);
 int absent=idC(pt(0,1));
 for(auto [l,r]:{pair{15,51},pair{15,54},pair{23,43},pair{23,46},pair{23,57},pair{23,58},pair{30,51},pair{51,60}}){
  int s=64*l+r;if(argc==5&&atoi(argv[4])!=s)continue;
  uint64_t raw=0,eligible=0,width=0,scalar=0,h=0,v=0;
  auto R=overlapEnds(l,r);
  for(auto const&e:R){
   auto atoms=inverse_atoms(e);
   for(auto const&t:P[4]){
    ++raw;if(!ok[product[t.c[1]][absent]][e.c[1]])continue;
    ++eligible;auto m=bad_from_atoms(atoms,t);if(m.size()<16)continue;++width;
    auto c=fast_demand(e,t,15);if(any_of(c.a.begin(),c.a.end(),[](int z){return !z;})||!enoughGB(c,m))continue;
    ++scalar;
    if(rich(m)){raise(richTargets[m],c);h+=bool(hats(m));v+=bool(cabs(m));}
    masksThin.insert(m);
    thin<<dec<<s<<" "<<hex<<t.f<<" "<<e.u<<" "<<e.v<<" ";
    for(U w:m.b)thin<<w<<" ";for(auto w:c.a)thin<<unsigned(w)<<" ";thin<<"\n";
   }
  }
  cerr<<"shape "<<s<<" raw "<<raw<<" omitted singleton "<<eligible<<" width "<<width<<" scalar "<<scalar<<" H "<<h<<" V "<<v<<endl;
 }
 vector<pair<F,C>>V(richTargets.begin(),richTargets.end());sort(V.begin(),V.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream rich(argv[3]);for(auto [f,c]:V){for(U w:f.b)rich<<hex<<w<<" ";for(auto w:c.a)rich<<unsigned(w)<<" ";rich<<endl;}
 cerr<<"distinct masks for thin "<<masksThin.size()<<" literal rich "<<V.size()<<endl;
}
