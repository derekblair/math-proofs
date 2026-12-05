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
#include "CutLookup.h"

int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[3].size()!=58)return 3;
 vector<Part>known3;
 for(auto p:P[3]){
  bool inc=false;eachPair(masks[p.c[1]],[&](int a,int b){inc|=a>=3;});
  if(inc)known3.push_back(p);
 }
 if(known3.size()!=9)return 4;
 vector<int>S;for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][2]==2)S.push_back(p);
 if(S.size()!=6)return 4;
 unordered_map<F,C,Hash> known;
 ifstream db(argv[2]);F f0;C c;uint64_t rows=0;
 while(db>>hex>>f0.b[0]>>f0.b[1]>>f0.b[2]>>f0.b[3]){
  for(int m=0;m<16;m++){int z;if(!(db>>z)||z<1||z>=18)return 5;c.a[m]=z;}
  if(support(f0)!=31||hats(f0))continue;++rows;
  unordered_map<F,int,Hash> seen;
  for(int p=0;p<120;p++){
   auto u=tr(f0,pl[p]);auto g=u;for(int q:S)g=min(g,tr(u,pl[q]));
   for(int q:S)if(tr(u,pl[q])==g)raise(known[g],cp(cp(c,p),q));
  }
 }
 cout<<"known finite no-H canonical "<<rows<<" S3 literal "<<known.size()<<endl;
 int back[1024],outMap[16][256],invMap[16][256];
 fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phi[q]|2]=q;
 for(int r=0;r<16;r++){
  fill(begin(invMap[r]),end(invMap[r]),-1);
  for(int q=0;q<256;q++){
   int z=phi[q]^packed(7,r,true),w=z&3;
   int a=w==2?back[z]:w==3?back[flip6(z)]:-1;outMap[r][q]=a;
   if(a>=0){if(invMap[r][a]>=0)return 6;invMap[r][a]=q;}
  }
 }
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 unordered_map<F,C,Hash> targets;
 for(int side=0;side<2;side++){
  uint64_t probes=0,H=0,V=0,cut=0,scalar=0;
  for(auto const&[a,c]:known)for(auto const&t:known3){
   ++probes;F m;
   each(a,[&](int z){
    for(U u=t.f;u;u&=u-1){int r=countr_zero(u);int q=side?invMap[r][z]:outMap[r][z];if(q>=0)m.set(q);}
   });
   F mate=tr(m,tau);
   for(int i=0;i<4;i++)m.b[i]=~(m.b[i]|mate.b[i]);
   if(!rich(m))continue;
   H+=bool(hats(m));V+=bool(cabs(m));
   Part const&other=side?mono:t;int otherMask=side?1:7;
   End R;
   for(int i=1;i<32;i++)R.c[i]=product[c.a[i>>1]][other.c[i&otherMask]];
   C d=fast_demand(R,side?t:mono,side?7:1);
   if(any_of(d.a.begin(),d.a.end(),[](int x){return !x;}))continue;++cut;
   if(!enoughGB(d,m))continue;++scalar;
   raise(targets[m],d);
  }
  cout<<"unknown "<<(side?"G":"E")<<" pairs "<<probes<<" H "<<H<<" V "<<V<<" cut "<<cut<<" scalar "<<scalar<<endl;
 }
 vector<pair<F,C>>R(targets.begin(),targets.end());sort(R.begin(),R.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[3]);for(auto [f,c]:R){for(U x:f.b)out<<hex<<x<<" ";for(auto z:c.a)out<<unsigned(z)<<" ";out<<endl;}
 cout<<"exact rich same-omission targets "<<R.size()<<endl;
}
