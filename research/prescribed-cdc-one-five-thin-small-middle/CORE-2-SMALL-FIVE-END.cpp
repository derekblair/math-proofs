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
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 auto TW=buildThin(argv[2]);
 int type=atoi(argv[3]),ts=atoi(argv[4]);assert(type==2||type==3);assert(ts==1||ts==2);
 vector<pair<int,int>> patterns;
 vector<Perm> allp; Perm r{0,1,2,3,4,5};do{if(r[0]==0)allp.push_back(r);}while(next_permutation(r.begin(),r.end()));
 for(int R: (type==3?vector<int>{7}:vector<int>{3,6})){
  Shape sr{R,63^R};vector<Perm> aut;for(auto q:allp)if(rel(sr,q)==sr)aut.push_back(q);
  for(int m=1;m<64;m++)if(popcount((unsigned)m)==ts){
   bool keep=true;for(auto p:aut)if(ren(m,p)<m)keep=false;
   if(keep)patterns.emplace_back(R,m);
  }
 }
 int B=(TW.size()+63)/64;
 vector<U> ix(256*B);array<int,256> freq{};
 for(int j=0;j<TW.size();j++)for(int q:TW[j].f){ix[q*B+j/64]|=1ull<<(j%64);freq[q]++;}
 vector<int> order(256);for(int i=0;i<256;i++)order[i]=i;
 sort(order.begin(),order.end(),[&](int a,int b){return freq[a]>freq[b];});
 unsigned all=0,scalar=0,thinTry=0,thinGhost=0,richTry=0;
 vector<Part> mids=(ts==1?vector<Part>{mono()}:P[2]);
 map<F,int> first;
 for(auto [R,m]:patterns){
 auto RR=endpoints(R);
 unsigned here=0,ths=0,rs=0;
 for(int j=0;j<RR.size();j++)for(auto const&t:mids){
  ++all;++here;
  if(all>1500000){cerr<<"UNKNOWN "<<all<<endl;return 3;}
  auto e=graft(graft(RR[j],m,t),1,mono());
  F allowed;
  for(int q=0;q<256;q++){int load=q<<2;if(!(e.f[load>>6]>>(load&63)&1))allowed.set(q);}
  if(!intersectsCap(e,allowed))continue;++scalar;
  auto T=normalize(allowed);
  if(rich(T)){
   ++richTry;++rs;
   if(++first[T]==1){
    cout<<"RICH "<<m<<" "<<j<<" "<<T.size();for(U f:T.b)cout<<" "<<hex<<f<<dec;cout<<endl;
   }
  }
  ++thinTry;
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
  if(open){cout<<"THIN "<<m<<" "<<j<<" "<<allowed.size()<<endl;++thinGhost;++ths;}
 }
 cerr<<"PAT "<<R<<" middle "<<m<<" env "<<here<<" thin ghost "<<ths<<" rich "<<rs<<endl;
 }
 cerr<<"DONE "<<all<<" scalar viable "<<scalar<<" thin tests "<<thinTry<<" thin ghosts "<<thinGhost<<" rich nodes "<<richTry<<" distinct "<<first.size()<<endl;
 return thinGhost?42:0;
}
