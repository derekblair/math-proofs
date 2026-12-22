#define EDGE_SMALL_LIBRARY
#include "EDGE-SMALL-AUDIT.cpp"

using Burden=array<array<F,4>,15>;
uint8_t rad[15][1024];
void initFib(){
 int k=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  for(int z=0;z<1024;z++){
   int w[6],v=1;for(int a=0;a<5;a++){w[a]=z>>(2*a)&3;v^=w[a];}w[5]=v;
   w[i]^=w[j];
   int m=0,c=0;for(int a=0;a<6&&c<4;a++)if(a!=j)m|=w[a]<<(2*c++);
   rad[k][z]=m;
  }
  ++k;
 }
}
Burden pack(End const&e){
 uint8_t count[15][256]{};
 for(int i=0;i<16;i++)for(U u=e.f[i];u;u&=u-1){
  int s=64*i+countr_zero(u);
  for(int k=0;k<15;k++)++count[k][rad[k][s]];
 }
 Burden t{};
 for(int j=0;j<15;j++)for(int m=0;m<256;m++){
  if(count[j][m]>4)abort();
  for(int i=0;i<count[j][m];i++)t[j][i].set(m);
 }
 return t;
}
unsigned exists5(Burden const& a,Burden const& b){
 unsigned good=0;
 for(int k=0;k<15;k++){
  bool yes=false;
  for(int i=0;i<4&&!yes;i++){
   auto const& x=a[k][i];auto const& y=b[k][3-i];
   yes=(x.b[0]&y.b[0])||(x.b[1]&y.b[1])||(x.b[2]&y.b[2])||(x.b[3]&y.b[3]);
  }
  good|=unsigned(yes)<<k;
 }
 return good;
}
uint64_t splits(Burden const&a,Burden const&b){
 uint64_t m=0;
 for(int k=0;k<15;k++)for(int i=0;i<4;i++){
  auto const&x=a[k][i];auto const&y=b[k][3-i];
  if((x.b[0]&y.b[0])||(x.b[1]&y.b[1])||(x.b[2]&y.b[2])||(x.b[3]&y.b[3]))m|=1ull<<(4*k+i);
 }
 return m;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;initC();initFib();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 ofstream out(argv[2]);
 for(auto [s,t]:{pair{3,5},pair{3,12},pair{3,13},pair{3,7},pair{7,11}}){
  auto l=endpoints(s),r=endpoints(t);
  vector<Burden>A,B;for(auto const&e:l)A.push_back(pack(e));for(auto const&e:r)B.push_back(pack(e));
  size_t gate=0,fail=0,robust=0,suc=0;array<uint64_t,32768> success{};uint64_t every=(1ull<<60)-1;
  for(int i=0;i<l.size();i++)for(int j=0;j<r.size();j++){
   auto const&a=l[i],&b=r[j];
   bool cut=true;for(int v:{1,2,4,8,16,31})if(!ok[a.c[v]][b.c[v]]){cut=false;break;}
   if(!cut)continue;++gate;
   auto mask=exists5(A[i],B[j]);uint64_t h=splits(A[i],B[j]);
   for(uint64_t w=every&~h;w;w&=w-1){
    int bit=countr_zero(w);out<<dec<<s<<" "<<t<<" "<<bit<<" "<<hex<<h;
    for(U q:a.f)out<<" "<<q;for(U q:b.f)out<<" "<<q;
    for(int u:{1,2,4,8,16,31})out<<" "<<unsigned(a.c[u]);
    for(int u:{1,2,4,8,16,31})out<<" "<<unsigned(b.c[u]);
    out<<endl;
   }
   every&=h;++success[mask];if(mask){++suc;continue;}
   ++fail;
   for(int k=1;k<32;k++)if(!ok[a.c[k]][b.c[k]]){cut=false;break;}
   if(!cut)continue;
   ++robust;
   if(robust<=4){
    out<<dec<<s<<" "<<t<<hex<<" "<<a.u<<" "<<a.v<<" "<<b.u<<" "<<b.v;
    for(U q:a.f)out<<" "<<q;for(U q:b.f)out<<" "<<q;
    for(int k=1;k<32;k++)out<<" "<<unsigned(a.c[k]);
    for(int k=1;k<32;k++)out<<" "<<unsigned(b.c[k]);out<<endl;
   }
  }
  vector<int> hit,minimum;
  for(int m=1;m<32768;m++)if(success[m]){
   bool least=true;for(int p:hit)if((p&m)==p){least=false;break;}
   if(least)hit.push_back(m);

  }
  int best=16;
  for(int m=1;m<32768;m++){
   int n=popcount(unsigned(m));if(n>best)continue;
   if(all_of(hit.begin(),hit.end(),[&](int x){return x&m;})){
    if(n<best){best=n;minimum.clear();}minimum.push_back(m);
   }
  }
  cerr<<"universal fixed splits";
  for(int k=0;k<15;k++)for(int d=1;d<=4;d++)if(every>>(4*k+d-1)&1)cerr<<" ("<<k<<","<<d<<","<<5-d<<")";
  cerr<<endl;
  cerr<<"minimum menu "<<best<<" masks";for(int m:minimum)cerr<<" "<<m;
  cerr<<" from "<<hit.size()<<" inclusion minima"<<endl;
  cerr<<"DONE "<<s<<" "<<t<<" gate "<<gate<<" sum-pass "<<suc<<" sum-fail "<<fail<<" fail-with-all-caps "<<robust<<endl;
 }
}
