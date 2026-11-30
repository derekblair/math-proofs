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


C needY(End const& R,Part const&u,int ss){
 C d;
 for(int m=0;m<16;m++){
  int x=(m&1)|((m&14)<<1), y=x|2;
  d.a[m]=cutLookup[cutIndex(m?R.c[x]:18,R.c[y],u.c[insert(ss,x)],u.c[insert(ss,y)])];
 }
 return d;
}
#ifndef EG_DIFF_DIAGNOSTIC
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;
 init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 auto lower=argc==6?P[3]:capMin3(P[3]);
 vector<pair<F,C>> db;F v; C c;ifstream raw(argv[2]);
 while(raw>>hex>>v.b[0]>>v.b[1]>>v.b[2]>>v.b[3]){
  for(auto &z:c.a){int a;if(!(raw>>a)||a<1||a>=18)return 4;z=a;}
  if(support(v)==31&&!hats(v))db.emplace_back(v,c);
 }
 if(db.size()!=12445)return 5;
 int back[1024];fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 ofstream proofs(argv[4]); unordered_map<F,C,Hash> roots;
 for(int ss:{7,14}){
  int cv[16][256];
  for(int r=0;r<16;r++)for(int q=0;q<256;q++){
   int z=phys5(q,1)^packed(ss,r,true),x=z&3;
   cv[r][q]=x==2?back[z]:x==3?back[flip6(z)]:-1;
  }
  vector<int>S;for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][2]==2&&(ss==7||pm[p][4]==4))S.push_back(p);
  if(S.size()!=(ss==7?6:2))return 6;
  for(int side=0;side<2;side++){
   unordered_map<F,C,Hash> known;
   for(auto [b,u]:db)for(int p=0;p<120;p++){
    F w=tr(b,pl[p]),h=w;for(int q:S)h=min(h,tr(w,pl[q]));
    c=cp(u,p);
    for(int q:S)if(tr(w,pl[q])==h)raise(known[h],cp(c,q));
   }
   uint64_t checked=0,rc=0,gated=0,last=0;
   for(auto const&[knownF,knownC]:known){
    array<F,16> atoms{};
    if(side==0){each(knownF,[&](int q){for(int i=0;i<16;i++)if(cv[i][q]>=0)atoms[i].set(cv[i][q]);});}
    else for(int i=0;i<16;i++)for(int q=0;q<256;q++)if(int z=cv[i][q];z>=0&&(knownF.b[z>>6]>>(z&63)&1))atoms[i].set(q);
    for(auto const& b:lower){
     ++checked;F used;for(U t=b.f;t;t&=t-1)used.add(atoms[countr_zero(t)]);
     F m=tr(used,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|used.b[j]);
     if(!rich(m))continue;++rc;
     End R;
     for(int i=1;i<32;i++)R.c[i]=side?product[knownC.a[i>>1]][mono.c[i&1]]:product[cap5(knownC,insert(61,i))][b.c[insert(ss,i)]];
     auto d=side?needY(R,b,ss):fast_demand(R,mono,1);
     if(any_of(d.a.begin(),d.a.end(),[](int q){return !q;}))continue;
     ++gated;if(!enoughGB(d,m))continue;++last;
     raise(roots[m],d);
     if(argc==6)continue;
     proofs<<dec<<ss<<" "<<side<<" "<<hex<<b.f<<" ";
     for(U x:knownF.b)proofs<<x<<" ";for(auto x:knownC.a)proofs<<unsigned(x)<<" ";
     for(U x:m.b) proofs<<x<<" ";proofs<<"\n";
    }
   }
   cout<<ss<<" unknown "<<(side?"G":"E")<<" known "<<known.size()<<" checked "<<checked<<" rich "<<rc<<" cuts "<<gated<<" scalar "<<last<<endl;
  }
 }
 vector<pair<F,C>> rr(roots.begin(),roots.end());sort(rr.begin(),rr.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[3]);for(auto [h,c]:rr){for(U x:h.b)out<<hex<<x<<" ";for(auto z:c.a)out<<unsigned(z)<<" ";out<<endl;}
 cout<<"different-omission rich coarse targets "<<rr.size()<<endl;
}
#endif
