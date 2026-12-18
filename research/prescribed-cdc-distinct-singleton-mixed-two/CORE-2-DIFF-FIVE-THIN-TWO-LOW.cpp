#include <cassert>
#include <tuple>
#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
#include "thin5_cohort.hpp"
End graft(End const&e,int marks,Part const&v){
 End a;
 for(int m=1;m<32;m++)a.c[m]=product[e.c[m]][v.c[insert(marks,m)]];
 int pal[4]{0,2,1,3};
 for(int w=0;w<16;w++)for(U S=e.f[w];S;S&=S-1){
  int z=64*w+countr_zero(S),q=0;
  for(int i=0;i<5;i++)q|=pal[z>>(2*i)&3]<<(2*i);
  for(U b=v.f;b;b&=b-1){
   int y=q^packed(marks,countr_zero(b),false),r=flip6(y);
   a.f[y>>6]|=1ull<<(y&63);a.f[r>>6]|=1ull<<(r&63);
  }
 }
 return a;
}
Part mono(){
 Part x{1,{}};
 x.c[0]=idC(pt(0,1));x.c[1]=idC(pt(1,0));return x;
}
int scalarCeiling(unsigned g){
 if((g&12)!=12)return 0;
 return idC((g&3)==3?pt(4,4):(g&3)==2?pt(1,2):(g&3)==1?pt(2,1):pt(1,1));
}
int scalarRaw(F f,int m){
 int s=0;
 each(f,[&](int q){
  q|=(1^(q&3)^(q>>2&3)^(q>>4&3)^(q>>6&3))<<8;
  int w=0;for(int i=0;i<5;i++)if(m>>i&1)w^=q>>(2*i)&3;
  s|=1<<w;
 });return s;
}
int put(int a,int b){ // actual pair envelope for the two possible pins, and equality style support mask
 return min(a,b);
}
bool intersectsCap(End const&e,F allowed){
 for(int m=1;m<32;m++){
  int q=insert(62,m),d=q==0?idC(pt(0,1)):q==31?idC(pt(1,0)):scalarCeiling(scalarRaw(allowed,q));
  if(!ok[d][e.c[m]])return false;
 }
 return true;
}
int thinCap(End const&e, C const& cap){
 for(int m=1;m<32;m++){
  int q=insert(62,m),d=q<16?cap.a[q]:swapped[cap.a[31^q]];
  if(!ok[d][e.c[m]])return false;
 }
 return true;
}
F normalize(F f){
 F x;each(f,[&](int q){int p=0,v=0;for(int i=0;i<4;i++){p|=(q>>(2*i+1)&1)<<i;v|=(q>>(2*i)&1)<<i;}x.set(16*p+v);});return x;
}
unsigned demand(int a,int b){
 a=max({0,a,b-1}); b=max({0,b,a-1});
 if(a>4||b>4)return 0;
 return pt(4-a,4-b);
}
int cutDemand(End const&E,int m){
 unsigned f=0;
 if(m==0){eachPair(masks[E.c[1]],[&](int a,int b){f|=demand(4-a,4-b);});}
 else{
  eachPair(masks[E.c[2*m]],[&](int a,int b){eachPair(masks[E.c[2*m+1]],[&](int c,int d){
   f|=demand(4-min(a,c),4-min(b,d));
  });});
 }
 return idC(canonC(f));
}
End packedEnd(F f,C c){
 int vis[5]{0,2,3,4,5};int mask=61;
 End e;
 for(int m=1;m<32;m++){int z=insert(mask,m);e.c[m]=z<16?c.a[z]:swapped[c.a[31^z]];}
 each(f,[&](int u){
  int p=u>>4,v=u&15;
  int y=0;
  for(int j=0;j<4;j++)y|=((v>>j&1)+2*(p>>j&1))<<(2*vis[j]);
  e.f[y>>6]|=1ull<<(y&63);
 });
 return e;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();
 int t=atoi(argv[2]);if(t!=3&&t!=5&&t!=6&&t!=12)return 2;
 ifstream dom(argv[3]);int k; U ff0; vector<Part> choices;
 while(dom>>dec>>k>>hex>>ff0){Part p{ff0,{}};for(int i=0;i<(1<<k);i++){int d;dom>>dec>>d;p.c[i]=d;}if(k==2)choices.push_back(p);}
 assert(choices.size()==3);
 Part Low{U(12),{}};
 for(auto const&a:choices){
  assert((Low.f&a.f)==Low.f);
  for(int i=0;i<4;i++)Low.c[i]=mergeC[Low.c[i]][a.c[i]];
 }
 vector<int> perms;
 set<tuple<int,int,int>> have;
 for(int p=0;p<120;p++){
  int a=0,b=0,c=0;
  for(int x=0;x<5;x++){if(pm[p][1<<x]==1)a=x;if(pm[p][1<<x]==2)b=x;if(pm[p][1<<x]==4)c=x;}
  if(t==12&&b>c)swap(b,c);
  if(have.emplace(a,t==3?0:b,t==12?c:0).second)perms.push_back(p);
 }
 if(perms.size()!=(t==3?5:t==12?30:20))return 3;
 auto TW=buildThin(argv[1]);
 int B=(TW.size()+63)/64;
 vector<U> ix(256*B);array<int,256> freq{};
 for(int j=0;j<TW.size();j++)for(int q:TW[j].f){ix[q*B+j/64]|=1ull<<(j%64);freq[q]++;}
 vector<int> order(256);for(int i=0;i<256;i++)order[i]=i;
 sort(order.begin(),order.end(),[&](int a,int b){return freq[a]>freq[b];});
 size_t thinGhost=0;
 ifstream in(argv[1]);F ff;C cc;int n=0;
 unsigned all=0,scalar=0,rich=0;map<F,int> uniq;
 while(in>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){
  for(int i=0;i<16;i++){int d;in>>hex>>d;cc.a[i]=d;}
  if(::rich(ff)||support(ff)!=31)continue;
  ++n;
  for(int p:perms){
   ++all;
   auto e=packedEnd(tr(ff,pl[p]),cp(cc,p));
   e=graft(graft(graft(e,2,mono()),t,Low),1,mono());
   F allowed;
   for(int q=0;q<256;q++){int load=q<<2;if(!(e.f[load>>6]>>(load&63)&1))allowed.set(q);}
   if(!intersectsCap(e,allowed))continue;++scalar;
   bool open=false;
   vector<int> forbid;for(int q:order)if(!allowed.has(q)&&freq[q])forbid.push_back(q*B);
   for(int k=0;k<B&&!open;k++){
    U w=k==B-1&&TW.size()%64?(1ull<<(TW.size()%64))-1:~U(0);
    for(int o:forbid){w&=~ix[o+k];if(!w)break;}
    for(;w&&!open;w&=w-1){
     auto const&TWg=TW[64*k+countr_zero(w)];
     if(!thinCap(e,TWg.cap))continue;
     for(auto const&v:TWg.members)if(containsF(allowed,v.f)&&thinCap(e,v.cap)){open=true;break;}
    }
   }
   if(open){
    ++thinGhost;
    if(thinGhost<=15){cerr<<"THIN "<<t<<" "<<n<<" "<<p<<" "<<allowed.size()<<endl;}
   }
   auto T=normalize(allowed);
   if(!::rich(T))continue;
   ++rich;++uniq[T];
   for(U f:T.b)cout<<hex<<f<<" ";
   for(int m=0;m<16;m++)cout<<hex<<cutDemand(e,m)<<" ";
   cout<<dec<<endl;
  }
 }
 if(n!=3257)return 4;
 cerr<<"DONE "<<all<<" scalar viable "<<scalar<<" thin ghosts "<<thinGhost<<" rich "<<rich<<" distinct "<<uniq.size()<<endl;
}
