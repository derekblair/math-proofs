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


struct Raw5{F f;C c;};
int phys5(int q,int omit){
 int z=0,pos=0;static int P[4]{0,3,1,2};
 for(int j=0;j<5;j++)if(j!=omit){
  int v=2*(q>>(4+pos)&1)+(q>>pos&1);z|=P[v]<<(2*j);++pos;
 }
 return z;
}
int cap5(C c,int m){return m<16?c.a[m]:swapped[c.a[31^m]];}
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[3].size()!=58)return 3;P[3]=capMin3(P[3]);if(P[3].size()!=6)return 4;
 vector<Raw5> Q;F f0;C c;ifstream min(argv[2]),cap(argv[3]);
 while(min>>hex>>f0.b[0]>>f0.b[1]>>f0.b[2]>>f0.b[3]){
  for(int m=0;m<16;m++){int j;if(!(cap>>j)||j<1||j>=18)return 5;c.a[m]=j;}
  Q.push_back({f0,c});
 }
 if(Q.size()!=17595)return 6;
 int back[1024];fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 ofstream out(argv[4]);unordered_set<F,Hash>M;
 for(int support3:{7,14}){
  int conv[16][256];
  for(int r=0;r<16;r++)for(int q=0;q<256;q++){
   int z=phys5(q,1)^packed(support3,r,true),o=z&3;
   int h=o==2?back[z]:o==3?back[flip6(z)]:-1;
   if(o>=2&&h<0)return 7;conv[r][q]=h;
  }
  uint64_t total=0,wide=0,cuts=0,scalar=0;
  for(int i=0;i<Q.size();i++)for(Part const&t:P[3]){
   ++total;F m{};
   each(Q[i].f,[&](int z){for(U w=t.f;w;w&=w-1){int x=conv[countr_zero(w)][z];if(x>=0)m.set(x);}});
   F mate=tr(m,tau);for(int i=0;i<4;i++)m.b[i]=~(m.b[i]|mate.b[i]);
   if(m.size()<16)continue;++wide;
   End R;for(int k=1;k<32;k++)R.c[k]=product[cap5(Q[i].c,insert(61,k))][t.c[insert(support3,k)]];
   C d=fast_demand(R,mono,1);
   if(any_of(d.a.begin(),d.a.end(),[](int x){return !x;}))continue;++cuts;
   if(!enoughGB(d,m))continue;++scalar;M.insert(m);
   out<<dec<<support3<<" "<<hex<<t.f<<" "<<i<<" 0 ";
   for(U x:m.b)out<<x<<" ";for(auto x:d.a)out<<unsigned(x)<<" ";out<<"\n";
  }
  cout<<"shape "<<support3<<" coarse "<<total<<" width "<<wide<<" cuts "<<cuts<<" scalar "<<scalar<<endl;
 }
 cout<<"distinct literal masks "<<M.size()<<endl;
}
