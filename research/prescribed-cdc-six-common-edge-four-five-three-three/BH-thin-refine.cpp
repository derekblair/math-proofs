#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"
#include <sstream>
#include <set>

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

struct Raw{F f;C c;};
End exactE(int s,Part const&a,Part const&b){
 int t=s^63;End e;
 for(int m=1;m<32;m++)e.c[m]=product[a.c[insert(s,m)]][b.c[insert(t,m)]];
 for(U x=a.f;x;x&=x-1)for(U y=b.f;y;y&=y-1){
  int z=packed(s,countr_zero(x),true)|packed(t,countr_zero(y),false),q=flip6(z);
  e.f[z>>6]|=U(1)<<(z&63);e.f[q>>6]|=U(1)<<(q&63);
 }
 return e;
}
#include "Atoms.h"
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();initGB();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 vector<Part> min3=capMinK(P[3],3),min4=capMinK(P[4],4);
 map<U,vector<Part>> own3,own4;
 auto group=[](auto&out,auto const&raw,auto const&low){
  for(auto q:raw){
   auto it=find_if(low.begin(),low.end(),[&](Part p){return (p.f&~q.f)==0;});
   if(it==low.end())abort();
   out[it->f].push_back(q);
  }
 };
 group(own3,P[3],min3);group(own4,P[4],min4);
 ifstream db(argv[2]);F ff;C cc;vector<Raw> Q;
 while(db>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){
  for(int m=0;m<16;m++){int j;if(!(db>>hex>>j)||j<1||j>=18)return 4;cc.a[m]=j;}
  if(support(ff)!=31||rich(ff))continue;
  unordered_map<F,int,Hash> seen;
  for(int p=0;p<120;p++){
   auto z=tr(ff,pl[p]);auto [it,ins]=seen.emplace(z,Q.size());
   if(ins)Q.push_back({z,cp(cc,p)});else raise(Q[it->second].c,cp(cc,p));
  }
 }
 if(Q.size()!=298615)return 5;
 ifstream low(argv[3]);ofstream out(argv[4]);int s,idx;U g,a,b;
 map<tuple<int,U,U,U>,set<int>> groups;
 while(low>>dec>>s>>hex>>g>>a>>b>>dec>>idx){
  if(s<0||s>=3||idx<0||idx>=Q.size())return 6;
  groups[{s,g,a,b}].insert(idx);
 }
 int shapes[3]{49,19,7};
 array<uint64_t,3> roots{},triples{},probes{},contains{},survive{};
 for(auto const&[key,ids]:groups){
  auto [caseID,g,a,b]=key;int s=shapes[caseID];++roots[caseID];
  for(auto const&h:own3.at(a))for(auto const&T:own3.at(b)){
   auto const&e=exactE(s,h,T);auto atoms=inverse_atoms(e);
   for(auto const&u:own4.at(g)){
    ++triples[caseID];
    auto m=bad_from_atoms(atoms,u);if(m.size()<16)continue;
    auto c=demandGB(e,u);
    if(any_of(c.a.begin(),c.a.end(),[](int r){return r==0;}))continue;
    for(int k:ids){
     ++probes[caseID];
     if(!subGB(Q[k].f,m))continue;++contains[caseID];
     if(!meetGB(Q[k].c,c))continue;
     if(++survive[caseID]<=100){
      out<<dec<<s<<" "<<k<<hex<<" "<<u.f<<" "<<h.f<<" "<<T.f<<dec;
      out<<"\n";
     }
    }
   }
  }
 }
 for(int i=0;i<3;i++)
  cout<<"shape "<<shapes[i]<<" targeted coarse "<<roots[i]<<" restored "<<triples[i]<<" probes "<<probes[i]<<" contains "<<contains[i]<<" residual "<<survive[i]<<endl;
}
