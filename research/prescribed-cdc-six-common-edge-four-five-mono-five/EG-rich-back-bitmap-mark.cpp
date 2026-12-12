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
F inverseCached(array<F,256>const& shifted,Token const&t){
 F f=full;
 for(int i:t.shifts){
  auto const& a=shifted[i];
  for(int k=0;k<4;k++)f.b[k]&=a.b[k];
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
int main(int argc,char**argv) {
 if(argc!=5)return 2;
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
 vector<vector<pair<int,Canon>>> edges;
 size_t calls=0;
 for(int i=0;i<states.size();i++) {
  F f=states[i].mask;edges.emplace_back();if(!hats(f))continue;
  array<F,256> shifted;for(int v=0;v<256;v++)shifted[v]=trans(f,v);
  for(int j=0;j<tokens.size();j++){
   F p=inverseCached(shifted,tokens[j]);calls++;
   if(i%193==0&&j%59==0&&p!=inverseFork(f,tokens[j]))return 19;
   if(rich(p))edges[i].emplace_back(j,put(p));
  }
 }
 vector<int> order(states.size());for(int i=0;i<order.size();i++)order[i]=i;
 sort(order.begin(),order.end(),[](int a,int b){return states[a].mask.size()>states[b].mask.size();});
 vector<int> pos(order.size());for(int i=0;i<order.size();i++)pos[order[i]]=i;
 cerr<<"reverse color closure "<<states.size()<<" probes "<<calls<<endl;
 for(int l=0;l<order.size();){
  int r=l+1,sz=states[order[l]].mask.size();
  while(r<order.size()&&states[order[r]].mask.size()==sz)r++;
  int rounds=0;bool again;
  do{
   again=false;rounds++;
   for(int j=l;j<r;j++){
    int i=order[j];auto &x=states[i];C both=x.root;raise(both,x.adv);
    if(!fully(both))continue;
    for(auto [t,k]:edges[i]){
     auto &z=states[k.i];auto d=cp(stepReq(both,tokens[t].c),k.p);
     if(improve(z.adv,d,z.stabilizer)&&pos[k.i]<r)again=true;
    }
   }
  }while(again);
  if(sz%5==0)cerr<<"size "<<sz<<" states "<<r-l<<" rounds "<<rounds<<endl;
  l=r;
 }
 size_t stored=0;
 // Put all labelled rich births into cardinality buckets. Larger masks
 // admit only the matching H/V anchor buckets of potential births.
 struct B {F f;C c;uint16_t H,V;};
 vector<B> births;
 for(auto g:raw_b){
  unordered_set<F,Hash> U0;
  for(int p=0;p<120;p++){
   auto f=tr(g.f,pl[p]);if(!U0.insert(f).second)continue;
   births.push_back({f,cp(g.c,p),uint16_t(hats(f)),uint16_t(cabs(f))});
  }
 }
 cerr<<"literal births "<<births.size()<<endl;
 vector<vector<int>> ix(32);
 for(int i=0;i<births.size();i++){
  auto &b=births[i];unsigned mask=(unsigned(b.H)<<16)|b.V;
  ix[countr_zero(mask)].push_back(i);
 }
 // For each birth bucket and each old load, its rows that use the load.
 // Every birth contained in a mask avoids every membership bit for forbidden loads.
 struct Ix {vector<array<U,256>> blocks;array<unsigned,256> freq{};};
 vector<Ix> all(32);
 vector<bool> liveState(states.size());
 for(int k=0;k<32;k++){
  auto &a=all[k];a.blocks.resize((ix[k].size()+63)/64);
  for(size_t q=0;q<ix[k].size();q++){
   each(births[ix[k][q]].f,[&](int v){a.blocks[q/64][v]|=U(1)<<(q%64);++a.freq[v];});
  }
 }
 size_t checks=0,need=0,hits=0,root=0,adv=0,probes=0,controls=0;
 for(int q=0;q<states.size();q++){
  auto &a=states[q];bool r=fully(a.root),u=fully(a.adv);if(!r&&!u)continue;
  unsigned m=(unsigned(hats(a.mask))<<16)|cabs(a.mask);
  bool got=false;
  F excluded;for(int j=0;j<4;j++)excluded.b[j]=~a.mask.b[j];
  vector<int> absent;each(excluded,[&](int i){absent.push_back(i);});
  for(;m;m&=m-1){
   int k=countr_zero(m);auto const &v=ix[k];auto const &A=all[k];
   sort(absent.begin(),absent.end(),[&](int i,int j){return A.freq[i]>A.freq[j];});
   checks+=v.size();
   for(size_t j=0;j<A.blocks.size();j++){
    auto const &blk=A.blocks[j];size_t left=v.size()-64*j;
    U live=left>=64?~U(0):((U(1)<<left)-1);
    for(int z:absent){live&=~blk[z];if(!live)break;}
    if(q%193==0&&j%103==0){
     U direct=0;
     for(int j0=0;j0<min<size_t>(64,left);j0++)if(subsets(births[v[64*j+j0]].f,a.mask))direct|=U(1)<<j0;
     if(direct!=live)return 20;++controls;
    }
    for(;live;live&=live-1){
     auto &b=births[v[64*j+countr_zero(live)]];
     if(!subsets(b.f,a.mask))return 21;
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
   }
  }
  hits+=got;liveState[q]=got;
  if(q%100==0)cerr<<"terminal "<<q<<" checks "<<checks<<" color "<<need<<" cut root "<<root<<" adv "<<adv<<" states "<<hits<<endl;
 }
 vector<vector<int>> reverse(states.size());
 for(int i=0;i<states.size();i++)for(auto [j,k]:edges[i])reverse[k.i].push_back(i);
 vector<int> Q;for(int i=0;i<states.size();i++)if(liveState[i])Q.push_back(i);
 for(int i=0;i<Q.size();i++)for(int j:reverse[Q[i]])if(!liveState[j]){liveState[j]=true;Q.push_back(j);}
 vector<F> U0;
 for(int i=0;i<states.size();i++)if(liveState[i]&&fully(states[i].root))U0.push_back(states[i].mask);
 sort(U0.begin(),U0.end());
 ofstream live(argv[4]);
 for(auto const& f:U0){for(U x:f.b)live<<hex<<x<<" ";live<<"\n";}
 cerr<<"live ancestor closure "<<Q.size()<<" of which roots "<<U0.size()<<endl;
 cerr<<"literal terminal bitmap direct-control blocks "<<controls<<endl;
 cerr<<"DONE states "<<states.size()<<" checks "<<checks<<" color "<<need<<" cut root "<<root<<" adv "<<adv<<" states "<<hits<<endl;
}

#endif
