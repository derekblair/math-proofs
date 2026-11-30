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
vector<Part> capMin3(vector<Part>const&raw){
 vector<Part> P;
 for(auto a:raw)if(none_of(raw.begin(),raw.end(),[&](Part b){return a.f!=b.f&&!(b.f&~a.f);}))P.push_back({a.f,{}});
 auto front=[](Part a,Part b){using T=tuple<int,U>;return T(-popcount(a.f),a.f)<T(-popcount(b.f),b.f);};
 sort(P.begin(),P.end(),front);
 for(auto a:raw){
  auto it=find_if(P.begin(),P.end(),[&](Part b){return !(b.f&~a.f);});
  if(it==P.end())abort();
  for(int m=0;m<8;m++)it->c[m]=idC(canonC(masks[it->c[m]]|masks[a.c[m]]));
 }
 for(auto a:raw){
  auto it=find_if(P.begin(),P.end(),[&](Part b){return !(b.f&~a.f);});
  if(it==P.end())abort();
  for(int m=0;m<8;m++)eachPair(masks[a.c[m]],[&](int x,int y){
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
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initGB();
 ifstream db(argv[1]),ghost(argv[2]);ofstream out(argv[3]);
 F f;C c;vector<Raw>P;
 while(db>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int j;db>>hex>>j;c.a[m]=j;}
  if(support(f)!=31||rich(f))continue;
  unordered_map<F,int,Hash> seen;
  for(int p=0;p<120;p++){
   auto z=tr(f,pl[p]);auto [it,ok0]=seen.emplace(z,P.size());
   if(ok0)P.push_back({z,cp(c,p)});else raise(P[it->second].c,cp(c,p));
  }
 }
 cerr<<"literal thin placed "<<P.size()<<endl; if(P.size()!=298615)return 3;
 array<unordered_map<F,C,Hash>,12> M;
 vector<tuple<F,C,int,U,U,U>> G;
 int shape;U g,r,t;
 while(ghost>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int j;ghost>>hex>>j;c.a[m]=j;}
  if(!(ghost>>dec>>shape>>hex>>g>>r>>t))return 4;
  int shapeids[12]{505,506,757,758,764,947,953,1639,1646,1703,1709,3599};
  int s=find(begin(shapeids),end(shapeids),shape)-begin(shapeids);
  if(s==12)return 5;
  if(s<0)return 5;
  G.push_back({f,c,s,g,r,t});raise(M[s][f],c);
 }
 array<unordered_map<F,vector<int>,Hash>,12> active;
 for(int s=0;s<12;s++){
  uint64_t contained=0,eligible=0;
  int nonempty=0;
  for(auto const&[m,c]:M[s]){
   vector<int> yes;
   for(int i=0;i<P.size();i++)if(subGB(P[i].f,m)){++contained;if(meetGB(P[i].c,c))yes.push_back(i);}
   if(yes.empty())continue;
   ++nonempty;eligible+=yes.size();active[s].emplace(m,move(yes));
  }
  cout<<"restore shape "<<s<<" unique "<<M[s].size()<<" literal "<<P.size()<<" all containments "<<contained<<" upper-cut targets "<<nonempty<<" rows "<<eligible<<endl;
 }
 uint64_t total=0,probes=0;
 int hits[12]{};
 for(auto const&[m,c,s,g,r,t]:G){
  auto i=active[s].find(m);if(i==active[s].end())continue;
  for(int idx:i->second){
   auto const&h=P[idx];++probes;
   if(!meetGB(h.c,c))continue;
   ++hits[s];++total;
   out<<dec<<s<<" "<<hex<<g<<" "<<r<<" "<<t<<dec<<" "<<idx<<"\n";
  }
 }
 cout<<"exact literal thin candidates ";for(auto h:hits)cout<<h<<" ";cout<<"probes after target envelope "<<probes<<endl;
}
