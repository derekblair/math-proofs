#include <queue>
#define BACKWARD_LIBRARY
#include "backward.cpp"

int pull[18][18], verify[18][18], andDem[18][18];
unsigned demand(int a,int b){
 a=max({0,a,b-1}); b=max({0,b,a-1});
 if(a>4||b>4)return 0;
 return pt(4-a,4-b);
}
void initDemand(){
 for(int i=0;i<18;i++)for(int j=0;j<18;j++){
  unsigned s=0,t=0;
  eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){
   s|=demand(max(4-a,3-b)-c,max(4-b,3-a)-d);
   t|=demand(4-min(a,c),4-min(b,d));
   verify[i][j]|=(a+c>=4&&b+d>=4);
  });});
  pull[i][j]=idC(canonC(s));andDem[i][j]=idC(canonC(t));
 }
}
C stepReq(C a,C b){
 C out;
 for(int m=0;m<16;m++)out.a[m]=pull[a.a[m]][b.a[m]];
 return out;
}
C getReq(C c,int mode){
 C out;
 for(int m=0;m<16;m++){
  // The paired local masks are m (x=0), then its complement.
  // Both choices for y impose simultaneous constraints on one x-half cost pair.
  unsigned x=0,y=0;
  if(m==0) x=demand(0,0);
  else eachPair(masks[c.a[m]],[&](int e,int f){x|=demand(4-e,3-f);});
  // For y=1, B's visible cut uses swapped pair of c(15^m).
  eachPair(masks[c.a[15^m]],[&](int e,int f){
    const int smallY=1+(mode==2), smallX=1+(mode==1);
    y|=demand(4-f-smallY,4-e-smallX);
  });
  out.a[m]=andDem[idC(canonC(x))][idC(canonC(y))];
 }
 return out;
}
struct Raw{F f;C c;};
struct Token{F f;vector<int> shifts;C c;};
vector<Raw> ordinary,raw_b;
vector<Token> tokens;
struct Canon{int i,p;};
struct State{F mask;vector<int> stabilizer;C root,adv;};
vector<State> states;
unordered_map<F,Canon,Hash> refs;

Canon put(F f) {
 auto it=refs.find(f);if(it!=refs.end())return it->second;
 F best=canon(f);int k=states.size();
 State s{best,{},{},{}};
 for(int p=0;p<120;p++){
  auto t=tr(best,pl[p]);
  if(t==best)s.stabilizer.push_back(p);
  refs.emplace(t,Canon{k,ip[p]});
 }
 states.push_back(move(s));
 return refs.at(f);
}
bool improve(C& c,C r,vector<int> const&st){
 bool any=false;
 for(int p:st) any|=raise(c,cp(r,p));
 return any;
}
F inverseFork(F m,Token const&t){
 F f=full;
 for(int i:t.shifts){
  f=overlap(f,trans(m,i));
  if(f.size()<16)return {};
 }
 f=tr(f,lm);
 return overlap(f,tr(f,tau));
}
bool fully(C c){for(auto i:c.a)if(!i)return false;return true;}
bool meetsDemand(C actual,C req){
 for(int i=0;i<16;i++)if(!verify[actual.a[i]][req.a[i]])return false;
 return true;
}

#ifndef BACKCUT_LIBRARY
bool scalarNecessary(F f,C req){
 for(int m=1;m<16;m++){
  unsigned b=0;
  each(f,[&](int x){int p=popcount(unsigned((x>>4)&m))&1,v=popcount(unsigned((x&15)&m))&1;b|=1u<<(2*p+v);});
  if((b&12)!=12)return false;
  int k=(b&3)==3?idC(pt(4,4)):(b&3)==2?idC(pt(1,2)):(b&3)==1?idC(pt(2,1)):idC(pt(1,1));
  if(!verify[k][req.a[m]])return false;
 }
 return true;
}
int main(int argc,char**argv) {
 if(argc!=4)return 2;
 init();initC();initDemand();
 ifstream o(argv[1]),s(argv[2]);ofstream ghosts(argv[3]);
 F f;C c;
 while(o>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int r;o>>r;c.a[m]=r;}
  (rich(f)?raw_b:ordinary).push_back({f,c});
 }
 sort(ordinary.begin(),ordinary.end(),[](Raw a,Raw b){int n=a.f.size(),m=b.f.size();return n==m?a.f<b.f:n<m;});
 vector<F> canon_t;
 vector<pair<F,Canon>> lit;
 unordered_map<F,Canon,Hash> lref;
 vector<C> cap;
 vector<vector<int>> stab;
 for(auto t:ordinary){
  bool min=true;
  for(auto [p,k]:lit)if(support(p)==support(t.f)&&subsets(p,t.f)){min=false;break;}
  if(!min)continue;
  int id=canon_t.size();canon_t.push_back(t.f);cap.push_back({});stab.emplace_back();
  for(int p=0;p<120;p++){
   F a=tr(t.f,pl[p]);
   if(t.f==a)stab[id].push_back(p);
   Canon q{id,ip[p]};
   if(lref.emplace(a,q).second)lit.emplace_back(a,q);
  }
 }
 sort(lit.begin(),lit.end(),[](auto a,auto b){int n=a.first.size(),m=b.first.size();return n==m?a.first<b.first:n>m;});
 for(auto t:ordinary){
  bool found=false;
  for(auto [p,k]:lit)if(support(p)==support(t.f)&&subsets(p,t.f)){
   improve(cap[k.i],cp(t.c,k.p),stab[k.i]);found=true;break;
  }
  if(!found)return 3;
 }
 for(auto [f,k]:lit){
  Token t{f,{},cp(cap[k.i],ip[k.p])};
  each(f,[&](int j){t.shifts.push_back(rm[j]);});
  if(!fully(t.c))return 4;
  tokens.push_back(move(t));
 }
 cerr<<"cut-capped minimal stencils "<<tokens.size()<<endl;
 size_t n=0;
 while(s>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int r;s>>r;c.a[m]=r;}
  if(!rich(f))return 5;
  auto q=put(f);auto &x=states[q.i];
  improve(x.root,cp(c,q.p),x.stabilizer);n++;
 }
 cerr<<"start "<<n<<" literal "<<states.size()<<" canonical targets"<<endl;
 size_t calls=0, gates=0, visits=0;
 priority_queue<pair<int,int>> Q;
 vector<char> queued(states.size());
 for(int i=0;i<states.size();i++)if(fully(states[i].root)){Q.push({states[i].mask.size(),i});queued[i]=1;}
 while(!Q.empty()){
  int i=Q.top().second;Q.pop();queued[i]=0;
  F f=states[i].mask;
  if(!hats(f))continue;
  C both=states[i].root;raise(both,states[i].adv);
  if(!fully(both)||!scalarNecessary(f,both))continue;
  if(++visits%200==0)cerr<<"live reverse "<<visits<<" states "<<states.size()<<" calls "<<calls<<" gate "<<gates<<endl;
  for(int j=0;j<tokens.size();j++){
   if(++calls>120000000){cerr<<"UNKNOWN after demand probes "<<calls<<endl;return 3;}
   C req=stepReq(both,tokens[j].c);
   if(!fully(req))continue;
   ++gates;
   F p=inverseFork(f,tokens[j]);
   if(!rich(p)||!scalarNecessary(p,req))continue;
   auto k=put(p);
   if(queued.size()<states.size())queued.resize(states.size());
   auto &z=states[k.i];auto d=cp(req,k.p);
   if(improve(z.adv,d,z.stabilizer)&&!queued[k.i]){Q.push({z.mask.size(),k.i});queued[k.i]=1;}
  }
 }
 cerr<<"reverse demand closure "<<states.size()<<" visits "<<visits<<" demand probes "<<calls<<" color probes "<<gates<<endl;
 size_t stored=0;
 // Put all labelled rich births into cardinality buckets. Larger masks
 // admit only the matching H/V anchor buckets of potential births.
 struct B {F f;C c;uint16_t H,V,w;};
 vector<B> births;
 for(auto g:raw_b){
  unordered_set<F,Hash> U0;
  for(int p=0;p<120;p++){
   auto f=tr(g.f,pl[p]);if(!U0.insert(f).second)continue;
   births.push_back({f,cp(g.c,p),uint16_t(hats(f)),uint16_t(cabs(f)),uint16_t(f.size())});
  }
 }
 cerr<<"literal births "<<births.size()<<endl;
 vector<vector<int>> ix(32);
 for(int i=0;i<births.size();i++){
  auto &b=births[i];unsigned mask=(unsigned(b.H)<<16)|b.V;
  ix[countr_zero(mask)].push_back(i);
 }
 for(auto &g:ix)sort(g.begin(),g.end(),[&](int i,int j){return births[i].w<births[j].w;});
 size_t checks=0,need=0,hits=0,root=0,adv=0;
 for(int q=0;q<states.size();q++){
  auto &a=states[q];bool r=fully(a.root),u=fully(a.adv);if(!r&&!u)continue;
  r&=scalarNecessary(a.mask,a.root);u&=scalarNecessary(a.mask,a.adv);if(!r&&!u)continue;
  unsigned m=(unsigned(hats(a.mask))<<16)|cabs(a.mask);
  bool got=false;int width=a.mask.size();
  for(;m;m&=m-1)for(int i:ix[countr_zero(m)]){
   auto &b=births[i];if(b.w>width)break;checks++;
   if(!subsets(b.f,a.mask))continue;
   need++;
   bool cr=r&&meetsDemand(b.c,a.root), ca=u&&meetsDemand(b.c,a.adv);
   if(cr||ca){
    root+=cr;adv+=ca;got=true;
    if(stored<1000){
     ghosts<<hex;for(auto x:a.mask.b)ghosts<<x<<" ";for(auto x:b.f.b)ghosts<<x<<" ";
     for(int j=0;j<16;j++)ghosts<<unsigned(a.root.a[j])<<" ";
     for(int j=0;j<16;j++)ghosts<<unsigned(a.adv.a[j])<<" ";
     for(int j=0;j<16;j++)ghosts<<unsigned(b.c.a[j])<<" ";
     ghosts<<dec<<cr<<" "<<ca<<"\n";stored++;
    }
   }
  }
  hits+=got;
  if(q%100==0)cerr<<"terminal "<<q<<" checks "<<checks<<" color "<<need<<" cut root "<<root<<" adv "<<adv<<" states "<<hits<<endl;
 }
 cerr<<"DONE states "<<states.size()<<" checks "<<checks<<" color "<<need<<" cut root "<<root<<" adv "<<adv<<" states "<<hits<<endl;
}

#endif
