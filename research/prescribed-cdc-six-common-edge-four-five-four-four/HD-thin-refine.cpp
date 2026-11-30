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


int byPair[5][5];
bool literalCap(C u,End const&R,Part const&x){
 for(int m=0;m<16;m++){
  int k=2*m;bool hit=false;
  eachPair(masks[u.a[m]],[&](int a,int b){
   if(hit)return;
   int c=byPair[a][b];
   hit=(!m||ok[product[c][x.c[k&15]]][R.c[k]])&&ok[product[c][x.c[(k|1)&15]]][R.c[k|1]];
  });
  if(!hit)return false;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initGB();
 for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1)byPair[a][b]=idC(pt(a,b));
 ifstream small(argv[1]);int n;U f;
 while(small>>dec>>n>>hex>>f){
  if(n<2||n>4)return 3;Part p{f,{}};
  for(int i=0;i<(1<<n);i++){int x;if(!(small>>dec>>x))return 3;p.c[i]=x;}
  P[n].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 4;
 vector<Part> min4=capMinK(P[4],4);
 map<U,vector<Part>> own;
 for(auto a:P[4]){
  auto i=find_if(min4.begin(),min4.end(),[&](Part b){return !(b.f&~a.f);});
  if(i==min4.end())return 5;own[i->f].push_back(a);
 }
 vector<Part> min3=capMinK(P[3],3);map<U,vector<Part>> own3;
 for(auto a:P[3]){
  auto i=find_if(min3.begin(),min3.end(),[&](Part b){return !(b.f&~a.f);});
  if(i==min3.end())return 5;own3[i->f].push_back(a);
 }
 ifstream coarse(argv[2]);ofstream out(argv[3]);F u;C c;
 int s;U g,a,b;map<tuple<int,U,U>,map<U,vector<Raw>>> targets;
 while(coarse>>dec>>s>>hex>>g>>a>>b){
  for(U&x:u.b)if(!(coarse>>x))return 6;
  for(auto&v:c.a){int x;if(!(coarse>>x)||x<1||x>=18)return 6;v=x;}
  targets[{s,a,b}][g].push_back({u,c});
 }
 uint64_t roots[4096]{},raw[4096]{},probes[4096]{},col[4096]{},survive[4096]{},shared[4096]{};int last=0;uint64_t controls=0,fullShortcut=0;
 for(auto const&[key,left]:targets){
  auto [s,a,b]=key;if(s<0||s>=4096)return 7;
  if(s!=last){if(last)cerr<<"finished "<<last<<" restored "<<raw[last]<<" residual "<<survive[last]<<endl;last=s;}
  roots[s]+=left.size();
  for(auto const&t:own.at(a))for(auto const&y:own.at(b)){
   auto const&R=exactE(s/64,s%64,t,y);++shared[s];
   if(all_of(R.f.begin(),R.f.end(),[](U x){return x==~U(0);})){
    for(auto const&[g,_]:left){raw[s]+=own.at(g).size();fullShortcut+=own.at(g).size();}
    continue;
   }
   auto W=inverse_atoms(R);
   for(auto const&[g,tests]:left)for(auto const&x:own.at(g)){
    ++raw[s];
    auto m=bad_from_atoms(W,x);if(m.size()<16)continue;
    for(auto h:tests){
     ++probes[s];if(!subGB(h.f,m))continue;++col[s];
     bool good=literalCap(h.c,R,x);
     if(controls<100000 && (controls<1024 || (col[s]%65537==0))){
      if(good!=meetGB(h.c,demandGB(R,x)))return 8;
      ++controls;
     }
     if(!good)continue;
     if(++survive[s]<=30){
      out<<dec<<s<<" "<<hex<<x.f<<" "<<a<<" "<<y.f;
      for(U w:h.f.b)out<<" "<<w;
      for(U w:h.c.a)out<<" "<<w;
      out<<endl;
     }
    }
   }
  }
 }
 cerr<<"full opposing physical endpoint bypassed known triples "<<fullShortcut<<endl;
 cerr<<"direct paired-cap controls against complete inverse "<<controls<<endl;
 for(int s:{1011,1014,1515,1518,1529,1530,1971,3324})cerr<<"shape "<<s<<" actual opposing endpoints built once "<<shared[s]<<endl;
 for(int s:{1011,1014,1515,1518,1529,1530,1971,3324})cout<<"shape "<<s<<" targeted coarse "<<roots[s]<<" restored "<<raw[s]<<" probes "<<probes[s]<<" contains "<<col[s]<<" residual "<<survive[s]<<endl;
}
