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
int main(int argc,char**argv){
 if(argc!=9)return 2;init();initC();initGB();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 int lowered=atoi(argv[4]),mode=atoi(argv[5]);int shape=atoi(argv[6]);
 if(lowered){P[3]=capMinK(P[3],3);P[4]=capMinK(P[4],4);}
 cout<<"lateral stencils "<<P[2].size()<<" "<<P[3].size()<<" "<<P[4].size()<<endl;
 if(lowered&&P[3].size()!=6)return 4;
 F f5;C c5;vector<F>P5;vector<C>C5;
 ifstream ff(argv[2]),cc(argv[3]);
 while(ff>>hex>>f5.b[0]>>f5.b[1]>>f5.b[2]>>f5.b[3]){
  for(int m=0;m<16;m++){int j;if(!(cc>>dec>>j)||j<1||j>=18)return 6;c5.a[m]=j;}
  P5.push_back(f5);C5.push_back(c5);
 }
 if(P5.size()!=17595)return 7;
 int absent=idC(pt(0,1));unordered_map<F,C,Hash> targets;
 unordered_map<F,vector<int>,Hash> cached;
 ofstream ghost(argv[8]);
 for(auto [l,r]:{pair{7,57},pair{7,58},pair{11,53},pair{11,54},pair{11,60},pair{14,51},pair{14,57},pair{25,39},pair{25,46},pair{26,39},pair{26,45},pair{56,15}}){
  int s=64*l+r; if(shape&&s!=shape)continue;
  auto E=overlapEnds(l,r);
  uint64_t viable=0,wide=0,h=0,v=0,thin=0,thinHit=0,sixteen=0,big=0;
  for(auto const&e:E)for(auto const&t:P[3]){
   if(mode&&!ok[product[t.c[1]][absent]][e.c[1]])continue;
   ++viable;auto m=unmatchedGB(e,t);if(m.size()<16)continue;++wide;
   C c=demandGB(e,t);
   if(mode&&any_of(c.a.begin(),c.a.end(),[](int n){return !n;}))continue;
   if(mode&&!enoughGB(c,m))continue;
   ++sixteen;
   if(rich(m)){
    h+=bool(hats(m));v+=bool(cabs(m));raise(targets[m],c);
   }
   auto t0=cached.find(m);
   if(t0==cached.end()){
    vector<int> idx;
    for(int i=0;i<P5.size();i++)if(subGB(P5[i],m))idx.push_back(i);
    t0=cached.emplace(m,move(idx)).first;
   }
   thinHit+=t0->second.size();
   bool found=false;
   for(int i:t0->second)if(!mode||meetGB(C5[i],c)){++thin;found=true;break;}
   if(found){
    if(big++<5)cerr<<"trial ghost "<<s<<" left-ft "<<hex<<t.f<<" right-arms "<<e.u<<" "<<e.v<<dec<<" target "<<m.size()<<endl;
    for(U u:m.b)ghost<<hex<<u<<" ";
    for(auto z:c.a)ghost<<unsigned(z)<<" ";
    ghost<<dec<<s<<" "<<hex<<t.f<<" "<<e.u<<" "<<e.v<<dec<<endl;
   }
  }
  cout<<"shape "<<s<<" lower "<<lowered<<" cuts "<<mode<<" arms "<<P[3].size()<<" eligible "<<viable<<" width>=16 "<<wide
      <<" scalar "<<sixteen<<" H "<<h<<" V "<<v<<" thin containment "<<thinHit<<" thin ghosts "<<thin<<endl;
 }
 cout<<"unique rich target masks "<<targets.size()<<"; cached complete thin inverse masks "<<cached.size()<<endl;
 vector<pair<F,C>> Q(targets.begin(),targets.end());
 sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});ofstream out(argv[7]);
 for(auto const&[f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
}
