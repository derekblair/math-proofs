#define ZERO_H_LIBRARY
#include "zero_h.cpp"
#include <map>
#include <set>
#include <array>
#include <numeric>
using Z=pair<uint16_t,uint16_t>;
Z project(F f){
 uint16_t p=0,v=0;
 for(int t=0;t<16;t++){auto x=row(f,t);if(x)p|=1<<t;v|=x;}
 return {p,v};
}
struct W{uint16_t p,v;int a,b;auto operator<=>(W const&)const=default;};
struct Twig{uint16_t a,b;int c0,c1;auto operator<=>(Twig const&)const=default;};
bool dominates(W a,W b){return !(a.p&~b.p) && !(a.v&~b.v) && a.a>=b.a && a.b>=b.b;}
bool domina(Twig a,Twig b){return !(a.a&~b.a) && !(a.b&~b.b) && a.c0>=b.c0 && a.c1>=b.c1;}
using U32=uint32_t;
U32 trans(int missing,uint16_t v){
 U32 result=0;
 for(unsigned r=v;r;r&=r-1){int x=countr_zero(r), y=(x&((1<<missing)-1))|((x>>missing)<<(missing+1));result|=1u<<y;}
 return result;
}
U32 plus32(U32 a,U32 b){
 U32 out=0;
 for(;a;a&=a-1)for(U32 r=b;r;r&=r-1)out|=1u<<(countr_zero(a)^countr_zero(r));
 return out;
}
pair<int,int> addcut(int a,int b,int u,int v){
 return {min({4,a+u,1+b+v}),min({4,b+v,1+a+u})};
}
int locCut(int missing,int m){
 int q=0,k=0;for(int i=0;i<6;i++)if(i!=missing)q|=(m>>i&1)<<k++;return q;
}
uint8_t reqD[2][18][18][18][18];
void initAg(){
 for(int f=0;f<2;f++)for(int ul=0;ul<18;ul++)for(int ur=0;ur<18;ur++)
 for(int wl=0;wl<18;wl++)for(int wr=0;wr<18;wr++){
  unsigned t=0;
  for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1){
   int k=idC(pt(a,b));
   if((!f||ok[product[k][ul]][wl])&&ok[product[k][ur]][wr])t|=pt(4-a,4-b);
  }
  reqD[f][ul][ur][wl][wr]=idC(canonC(t));
 }
}
C makeReq(C a,C b,C t,int i,int j){
 C out{};
 for(int h=0;h<16;h++){
  int u=h<<1,w=u|1;
  int U=get(t,locCut(1,u)),W=get(t,locCut(1,w));
  int Lo=product[get(a,locCut(i,u))][get(b,locCut(j,u))];
  int Hi=product[get(a,locCut(i,w))][get(b,locCut(j,w))];
  out.a[h]=reqD[h!=0][U][W][Lo][Hi];
 }
 return out;
}
#ifndef J_DUAL_GHOSTS_LIB
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initAg();
 map<Z,pair<int,int>> Q;map<Z,pair<int,int>> T;map<Z,C> fullQ;map<Z,C> fullT;
 ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(rich(f)||support(f)!=31)continue;
  for(int p=0;p<120;p++){
   auto z=project(tr(f,pl[p]));int b=get(c,pm[ip[p]][1]),u=0,v=0;
   eachPair(masks[b],[&](int a,int b){u=max(a,u);v=max(b,v);});
   auto &r=Q[z];r.first=max(r.first,u);r.second=max(r.second,v);
   Z tc{uint16_t(z.first&0xaaaa),uint16_t(z.second&0xaaaa)}; auto &s=T[tc];s.first=max(s.first,u);s.second=max(s.second,v);
   auto C1=cp(c,p);raise(fullQ[z],C1);raise(fullT[tc],C1);
  }
 }
 vector<W> W0, Wthin;
 for(auto [u,cost]:Q)W0.push_back({u.first,u.second,cost.first,cost.second});
 for(auto w:W0)if(!any_of(W0.begin(),W0.end(),[&](W a){return a!=w && dominates(a,w);}))Wthin.push_back(w);
 vector<Twig> T0,Tthin;
 for(auto [u,c]:T)T0.push_back({u.first,u.second,c.first,c.second});
 for(auto v:T0)if(!any_of(T0.begin(),T0.end(),[&](Twig a){return a!=v&&domina(a,v);}))Tthin.push_back(v);
 cerr<<"W known "<<W0.size()<<" lower "<<Wthin.size()<<" U known "<<T0.size()<<" lower "<<Tthin.size()<<endl;
 vector<vector<W>> WC(Wthin.size()); vector<vector<Twig>> TC(Tthin.size());
 for(auto w:W0){auto p=find_if(Wthin.begin(),Wthin.end(),[&](W a){return dominates(a,w);});if(p==Wthin.end())abort();WC[p-Wthin.begin()].push_back(w);}
 for(auto w:T0){auto p=find_if(Tthin.begin(),Tthin.end(),[&](Twig a){return domina(a,w);});if(p==Tthin.end())abort();TC[p-Tthin.begin()].push_back(w);}
 map<uint16_t,C>root;ofstream gfile(argv[3]);
 for(auto t:Tthin)if(!t.a||!t.b)abort();
 for(auto [i,j]:{pair{0,1},pair{0,2},pair{1,2},pair{2,3}}){
  uint64_t raw=0,pass=0,fail=0,allBad=0;int low=16;
  set<U32> Bad;
  unordered_map<U32,int> hist;
  uint64_t exact=0,exactGate=0,exactBad=0,anchorCandidates=0, demandGated=0;set<U32> exactMasks;
  for(int wi=0;wi<Wthin.size();wi++)for(int wj=0;wj<Wthin.size();wj++){
   auto u=Wthin[wi],v=Wthin[wj];
   auto [a,b]=addcut(i?u.a:0,i?u.b:1,j?v.a:0,j?v.b:1);
   U32 k0=trans(i,u.p),k1=trans(i,u.v),l0=trans(j,v.p),l1=trans(j,v.v);
   U32 q=(plus32(k0,l1)|plus32(k1,l0))&0xaaaaaaaau, p=plus32(k1,l1)&0xaaaaaaaau;
   if(q==0xaaaaaaaau||p==0xaaaaaaaau)continue;
   for(int ti=0;ti<Tthin.size();ti++){auto tw=Tthin[ti];
    ++raw;
    auto [u,v]=addcut(tw.c0,tw.c1,0,1);
    if(a+u<4||b+v<4)continue;++pass;
    U32 meet=plus32(q,trans(1,tw.a))|plus32(p,trans(1,tw.b));
    U32 missed=0x55555555u&~meet;
    low=min(low,popcount(meet));
    if(!missed)continue;++fail;
    if(!meet)++allBad;
    Bad.insert(missed);++hist[missed];
    for(auto uu:WC[wi])for(auto vv:WC[wj]){
     auto [g,h]=addcut(i?uu.a:0,i?uu.b:1,j?vv.a:0,j?vv.b:1);
     auto ww=(plus32(trans(i,uu.p),trans(j,vv.v))|plus32(trans(i,uu.v),trans(j,vv.p)))&0xaaaaaaaau;
     auto pp=plus32(trans(i,uu.v),trans(j,vv.v))&0xaaaaaaaau;
     for(auto tt:TC[ti]){
      ++exact;
      auto [e,f]=addcut(tt.c0,tt.c1,0,1);if(g+e<4||h+f<4)continue;
      ++exactGate;
      auto mm=0x55555555u&~(plus32(ww,trans(1,tt.a))|plus32(pp,trans(1,tt.b)));
      if(mm){
       ++exactBad;anchorCandidates+=popcount(mm);exactMasks.insert(mm);if(mm&~missed)abort();
       auto demand=makeReq(fullQ[{uu.p,uu.v}],fullQ[{vv.p,vv.v}],fullT[{tt.a,tt.b}],i,j);
       if(any_of(demand.a.begin(),demand.a.end(),[](int x){return !x;}))continue;
       ++demandGated;
       gfile<<dec<<i<<" "<<j<<" "<<hex<<uu.p<<" "<<uu.v<<" "<<vv.p<<" "<<vv.v<<" "<<tt.a<<" "<<tt.b<<" "<<mm<<endl;
       uint16_t bmask=0;for(U32 v=mm;v;v&=v-1)bmask|=1<<(countr_zero(v)/2);
       raise(root[bmask],demand);
      }
     }
    }
   }
  }
  cout<<"DONE "<<i<<" "<<j<<" raw "<<raw<<" cut "<<pass<<" missing some "<<fail<<" missing all "<<allBad<<" least attainable "<<low<<" unique missing masks "<<Bad.size()<<endl;
  cout<<"EXACT "<<i<<" "<<j<<" combinations "<<exact<<" cut "<<exactGate<<" exact missed "<<exactBad<<" total missing anchors "<<anchorCandidates<<" unique "<<exactMasks.size()<<" full C gate "<<demandGated<<endl;for(auto w:exactMasks)cout<<"EXACT_MASK "<<i<<" "<<j<<" "<<hex<<w<<dec<<" "<<popcount(w)<<endl;
  for(auto w:Bad)if(popcount(w)>=8)cout<<"MASK "<<hex<<w<<dec<<" occurrences "<<hist[w]<<endl;
 }
 ofstream out(argv[2]);for(auto [m,c]:root){out<<hex<<m;for(auto u:c.a)out<<" "<<unsigned(u);out<<endl;}
 cerr<<"root masks "<<root.size()<<endl;
}

#endif
