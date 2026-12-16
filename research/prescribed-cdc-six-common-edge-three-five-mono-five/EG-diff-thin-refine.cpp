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
 if(argc!=6)return 2;init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 vector<Part>min3=capMin3(P[3]);map<U,vector<Part>> own;
 for(auto p:P[3]){
  auto i=find_if(min3.begin(),min3.end(),[&](Part x){return !(x.f&~p.f);});
  if(i==min3.end())return 4;own[i->f].push_back(p);
 }
 vector<F>L;F ff;C c;unordered_map<F,int,Hash> ids;ifstream min(argv[2]);
 while(min>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){ids.emplace(ff,L.size());L.push_back(ff);}
 if(L.size()!=17595)return 5;
 vector<int>I;for(int i=0;i<L.size();i++)I.push_back(i);
 sort(I.begin(),I.end(),[&](int i,int j){return pair{-L[i].size(),i}<pair{-L[j].size(),j};});
 ifstream co(argv[3]);int shape;U p,g,t;
 map<tuple<int,int>,map<U,vector<Raw5>>> G;vector<bool>wanted(L.size());
 while(co>>dec>>shape>>hex>>p>>g>>t){
  if((shape!=7&&shape!=14)||g>=L.size()||t||!own.contains(p))return 6;
  for(U&x:ff.b)if(!(co>>x))return 6;
  for(auto&x:c.a){int j;if(!(co>>j)||j<1||j>=18)return 6;x=j;}
  G[{shape,int(g)}][p].push_back({ff,c});wanted[g]=true;
 }
 ifstream db(argv[4]);vector<unordered_map<F,C,Hash>> C5(L.size());uint64_t links=0,raw=0;
 while(db>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){
  for(auto&x:c.a){int j;if(!(db>>j)||j<1||j>=18)return 7;x=j;}
  if(support(ff)!=31||rich(ff))continue;++raw;
  auto i=find_if(I.begin(),I.end(),[&](int j){return subGB(L[j],ff);});
  if(i==I.end())return 8;
  for(int p=0;p<120;p++){
   int j=ids.at(tr(L[*i],pl[p]));if(!wanted[j])continue;++links;
   raise(C5[j][tr(ff,pl[p])],cp(c,p));
  }
 }
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 int back[1024];fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 ofstream ghosts(argv[5]);
 cout<<"owner thin canon "<<raw<<" links "<<links<<" targeted E/G rows "<<G.size()<<endl;
 for(int support3:{7,14}){
  int cv[16][256];
  for(int r=0;r<16;r++)for(int q=0;q<256;q++){
   int z=phys5(q,1)^packed(support3,r,true),x=z&3;
   cv[r][q]=x==2?back[z]:x==3?back[flip6(z)]:-1;
  }
  uint64_t roots=0,triples=0,checks=0,disj=0,live=0;
  for(auto const&[tag,cases]:G){
   auto [s,j]=tag;
   if(s!=support3)continue;roots+=cases.size();
   for(auto const&[h,b]:C5[j]){
    array<F,16>A{};
    each(h,[&](int q){for(int i=0;i<16;i++){int z=cv[i][q];if(z>=0)A[i].set(z);}});
    for(auto const&[g,rows]:cases)for(auto const&u:own.at(g)){
     ++triples;F vis{};
     for(U p=u.f;p;p&=p-1)vis.add(A[countr_zero(p)]);
     bool need=false;C d;
     for(auto const&e:rows){
      ++checks;
      bool hit=false;for(int j=0;j<4;j++)hit|=bool(e.f.b[j]&vis.b[j]);if(hit)continue;++disj;
      if(!need){
       End R;for(int k=1;k<32;k++)R.c[k]=product[cap5(b,insert(61,k))][u.c[insert(support3,k)]];
       d=fast_demand(R,mono,1);need=true;
      }
      if(!meetGB(e.c,d))continue;
      if(++live<=50){
       ghosts<<dec<<s<<" "<<hex<<u.f<<" ";for(U w:e.f.b)ghosts<<w<<" ";for(U w:h.b)ghosts<<w<<" ";ghosts<<endl;
      }
     }
    }
   }
  }
  cout<<"shape "<<support3<<" coarse owner roots "<<roots<<" known pairs "<<triples<<" true thin probes "<<checks<<" color disjoint "<<disj<<" final cuts "<<live<<endl;
 }
}
