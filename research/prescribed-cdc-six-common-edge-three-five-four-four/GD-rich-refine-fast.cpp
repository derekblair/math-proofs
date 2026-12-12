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
 for(U t=small.f;t;t&=t-1)s.push_back(packed(7,countr_zero(t),true));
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
   if((!m||ok[product[d][s.c[x&7]]][e.c[x]])&&ok[product[d][s.c[(x|1)&7]]][e.c[x|1]])r|=pt(4-a,4-b);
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
End exactE(int s,int t,Part const&a,Part const&b){
 End e;
 for(int m=1;m<32;m++)e.c[m]=product[a.c[insert(s,m)]][b.c[insert(t,m)]];
 for(U x=a.f;x;x&=x-1)for(U y=b.f;y;y&=y-1){
  int z=packed(s,countr_zero(x),true)^packed(t,countr_zero(y),false),q=flip6(z);
  e.f[z>>6]|=U(1)<<(z&63);e.f[q>>6]|=U(1)<<(q&63);
 }
 return e;
}

#include "Atoms.h"
#include "CutLookup.h"
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initGB();init_cut_lookup();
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
 ifstream keep(argv[2]);F ff;set<F>K;
 while(keep>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3])K.insert(ff);
 if(K.empty())return 4;
 int absent=idC(pt(0,1));unordered_map<F,C,Hash> exact;
 for(int s:{1011,1014,1017,1018,1773,1774,1788,1977}){
  uint64_t roots=0,triples=0,pruned=0,cont=0,keepN=0;
  for(Part const&a:min4)for(Part const&h:min4){
   End lo=exactE(s/64,s%64,a,h);auto T=inverse_atoms(lo);
   vector<U>active;
   for(Part const&t:min3){
    if(!ok[product[t.c[1]][absent]][lo.c[1]])continue;
    auto lower=bad_from_atoms(T,t);
    if(!rich(lower)||!K.contains(canon(lower)))continue;
    C need=fast_demand(lo,t,7);
    if(any_of(need.a.begin(),need.a.end(),[](int r){return !r;}))continue;
    if(!enoughGB(need,lower))continue;
    ++roots;active.push_back(t.f);
   }
   if(active.empty())continue;
   for(auto const&a0:own4.at(a.f))for(auto const&b:own4.at(h.f)){
    auto R=exactE(s/64,s%64,a0,b);auto atoms=inverse_atoms(R);
    for(U g:active)for(auto const&u:own3.at(g)){
     ++triples;
     if(!ok[product[u.c[1]][absent]][R.c[1]])continue;
     ++pruned;auto m=bad_from_atoms(atoms,u);
     if(!rich(m))continue;++cont;
     C dem=fast_demand(R,u,7);
     if(any_of(dem.a.begin(),dem.a.end(),[](int r){return !r;}))continue;
     if(!enoughGB(dem,m))continue;
     ++keepN;raise(exact[m],dem);
    }
   }
  }
  cout<<"shape "<<s<<" live coarse "<<roots<<" restored "<<triples<<" paired singleton "<<pruned<<" richness "<<cont<<" scalar eligible "<<keepN<<endl;
 }
 vector<pair<F,C>>Q(exact.begin(),exact.end());sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[3]);for(auto [f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(auto z:c.a)out<<unsigned(z)<<" ";out<<endl;}
 cout<<"retained exact rich targets "<<Q.size()<<endl;
}
