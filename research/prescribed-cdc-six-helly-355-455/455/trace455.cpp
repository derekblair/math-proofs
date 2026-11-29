#define BACKWARD_LIBRARY
#include "backward.cpp"
#include <bitset>
#include <map>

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

using SmallCut=array<int,16>;
struct Small {U lower,upper;SmallCut cuts;};
int revCoord[256],wA[256],wB[256],labelX[256],pay[6][1024];
void init355(){
 for(int z=0;z<256;z++){
  unsigned p=z>>4,v=z&15;
  int x=2*(popcount(p)&1)+(1^(popcount(v)&1));
  labelX[z]=x;
  for(int j=0;j<4;j++){
   int u=2*(p>>j&1)+(v>>j&1);
   wA[z]|=u<<(2*j);wB[z]|=(u==1?2:u==2?1:u)<<(2*j);
  }
  revCoord[64*x+(wA[z]&63)]=z;
 }
 array<int,3> p{1,2,3};
 int k=0;
 do{
  for(int i=0;i<1024;i++)for(int j=0;j<5;j++){
   int z=i>>(2*j)&3;
   if(z)pay[k][i]|=p[z-1]<<(2*j);
  }
  k++;
 }while(next_permutation(p.begin(),p.end()));
}
F allowed455(Sl const& s,U want){
 F f;
 Sl matches;
 U shifted[4][4];
 for(int y=0;y<4;y++)for(int t=0;t<4;t++){
  U b=s.a[y];
  if(t&1)b=((b&0x0000ffff0000ffffull)<<16)|((b>>16)&0x0000ffff0000ffffull);
  if(t&2)b=(b<<32)|(b>>32);
  shifted[y][t]=b;
 }
 for(;want;want&=want-1){
  int z=countr_zero(want);
  matches.a[z&3]|=shifted[z>>2&3][z>>4];
 }
 for(int x=0;x<4;x++)
  for(U ok=~matches.a[x];ok;ok&=ok-1)f.set(revCoord[64*x+countr_zero(ok)]);
 return overlap(f,tr(f,tau));
}
C needed455(C B,SmallCut const& small){
 C ans;
 for(int m=0;m<16;m++){
  int t=m&12;
  unsigned A=0,D=0;
  if(m==0)A=demand(0,0);
  else eachPair(masks[B.a[m]],[&](int c,int d){A|=demand(4-c-small[t],4-d-small[15^t]);});
  eachPair(masks[B.a[15^m]],[&](int c,int d){D|=demand(4-d-small[t+2],4-c-small[15^(t+2)]);});
  ans.a[m]=andDem[idC(canonC(A))][idC(canonC(D))];
 }
 return ans;
}
bool relative455(F A,const array<F,256>& shifts,U options){
 array<F,4> sum{},D{};
 each(A,[&](int i){sum[labelX[i]].add(shifts[wA[i]]);});
 for(;options;options&=options-1){
  int u=countr_zero(options),x=u&3,y=u>>2&3,t=u>>4,r=3^x^y^t;
  for(int i=0;i<4;i++)D[i^x].add(trans(sum[i],(t<<4)|(r<<6)));
 }
 bitset<1024> h;
 for(int i=0;i<4;i++)each(D[i],[&](int z){
  z+=256*i;for(int p=0;p<6;p++)h.set(pay[p][z]);
 });
 if(h.count()>=1021)return true;
 vector<int> hole;
 for(int i=0;i<1024;i++)if(!h.test(i))hole.push_back(i);
 for(int i=0;i<5;i++)for(int j=i+1;j<6;j++){
  int sh=(1<<(2*i))|(j==5?0:1<<(2*j));
  for(int z:hole)if(!h.test(z^sh)&&!h.test(z^(sh<<1))&&!h.test(z^(3*sh)))return false;
 }
 return true;
}
#ifndef BK355_LIBRARY
int main(int argc,char**argv) {
 if(argc!=5)return 2;
 init();initC();initDemand();init355();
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
 vector<vector<Raw>> actual;
 vector<vector<int>> stab;
 for(auto t:ordinary){
  bool min=true;
  for(auto [p,k]:lit)if(support(p)==support(t.f)&&subsets(p,t.f)){min=false;break;}
  if(!min)continue;
  int id=canon_t.size();canon_t.push_back(t.f);cap.push_back({});actual.emplace_back();stab.emplace_back();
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
   improve(cap[k.i],cp(t.c,k.p),stab[k.i]);
   for(int u:stab[k.i]){
    auto f=tr(tr(t.f,pl[k.p]),pl[u]);auto c=cp(cp(t.c,k.p),u);
    actual[k.i].push_back({f,c});
   }
   found=true;break;
  }
  if(!found)return 3;
 }
 vector<vector<Raw>> real;
 for(auto [f,k]:lit){
  Token t{f,{},cp(cap[k.i],ip[k.p])};
  each(f,[&](int j){t.shifts.push_back(rm[j]);});
  if(!fully(t.c))return 4;
  tokens.push_back(move(t));
  unordered_map<F,C,Hash> unique;
  for(auto [f,c]:actual[k.i]){
   auto z=tr(f,pl[ip[k.p]]);auto d=cp(c,ip[k.p]);
   raise(unique[z],d);
  }
  real.emplace_back();
  for(auto [f,c]:unique)real.back().push_back({f,c});
 }
 cerr<<"cut-capped minimal stencils "<<tokens.size()<<endl;
 vector<Small> catalog;
 U lo,up;string str;
 while(s>>hex>>lo>>up>>str){
  SmallCut x{};for(int i=0;i<16;i++)x[i]=str[i]-'0';catalog.push_back({lo,up,x});
 }
 vector<int> fix;
 int push[5][5][5]{};
 for(int p=0;p<120;p++){
  int i=0,t=0,u=0;for(;pm[p][1<<i]!=16;i++){}
  for(;pm[p][1<<t]!=4;t++){}
  for(;pm[p][1<<u]!=8;u++){}
  push[i][t][u]=p;
  if(i==4&&((t==2&&u==3)||(t==3&&u==2)))fix.push_back(p);
 }
 vector<Raw> rs=ordinary;rs.insert(rs.end(),raw_b.begin(),raw_b.end());
 size_t count=0,potential=0,screened=0,retained=0;
 for(auto const& e:rs){
  if(support(e.f)!=31||hats(e.f))continue;
  unordered_set<F,Hash> seen;
  for(int y=0;y<5;y++)for(int t=0;t<5;t++)for(int u=t+1;u<5;u++)if(y!=t&&y!=u){
   int p=push[y][t][u],cut=ub(get(e.c,1<<y));
   F B=tr(e.f,pl[p]);if(seen.contains(B))continue;
   for(int q:fix)seen.insert(tr(B,pl[q]));
   auto S=makeSl(B,1);auto Cc=cp(e.c,p);
   array<F,256> shifts{};
   F common;each(B,[&](int z){common.set(wB[z]);});
   bool pre=false;
   for(auto const& small:catalog){
    if(cut+small.cuts[2]<4)continue;
    F m=allowed455(S,small.lower);if(!hats(m))continue;
    potential++;
    if(!pre){for(int k=0;k<256;k++)shifts[k]=trans(common,k);pre=true;}
    if(!relative455(m,shifts,small.upper)){screened++;continue;}
    auto q=put(m);auto &x=states[q.i];retained++;
    improve(x.root,cp(needed455(Cc,small.cuts),q.p),x.stabilizer);
   }
  }
  if(++count%1000==0)cerr<<"seed input "<<count<<" candidate "<<potential<<" screened "<<screened<<" retained "<<retained<<" masks "<<states.size()<<endl;
 }
 cerr<<"start "<<retained<<" canonical "<<states.size()<<" candidates "<<potential<<" screened "<<screened<<endl;
 vector<vector<pair<int,Canon>>> edges;
 size_t calls=0;
 for(int i=0;i<states.size();i++) {
  F f=states[i].mask;edges.emplace_back();if(!hats(f))continue;
  for(int j=0;j<tokens.size();j++){
   F p=inverseFork(f,tokens[j]);calls++;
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

 struct Parent {int s,t,p;};
 vector<vector<Parent>> parent(states.size());
 for(int i=0;i<states.size();i++)for(auto [t,k]:edges[i])parent[k.i].push_back({i,t,k.p});
 ifstream in(argv[4]);F m,g;C dummy,base;int roots,inner;
 struct Item{int s;F f;};
 vector<Item> Q;
 vector<unordered_map<F,C,Hash>> cache(states.size());
 uint64_t accepted=0,rejectedColors=0,rejectedCuts=0,generated=0,nRoot=0,ghostCount=0;
 auto add=[&](int i,F g,C c){
  auto [it,newRow]=cache[i].try_emplace(g,c);
  if(newRow||raise(it->second,c))Q.push_back({i,g});
 };
 while(in>>hex>>m.b[0]>>m.b[1]>>m.b[2]>>m.b[3]>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
  for(int j=0;j<32;j++){int q;in>>q;}
  for(int j=0;j<16;j++){int q;in>>q;base.a[j]=q;}
  in>>dec>>roots>>inner;
  auto r=refs.at(m);
  if(r.p!=0&&states[r.i].mask!=m)return 6;
  add(r.i,g,base);ghostCount++;
 }
 for(int k=0;k<Q.size();k++){
  auto [s,f]=Q[k];auto c=cache[s].at(f);
  if(hats(f)&&meetsDemand(c,states[s].root)){
    nRoot++;
    if(nRoot<=100){
     ghosts<<hex;
     for(U v:states[s].mask.b)ghosts<<v<<" ";for(U v:f.b)ghosts<<v<<" ";
     for(auto v:c.a)ghosts<<unsigned(v)<<" ";
     ghosts<<dec<<endl;
    }
  }
  for(auto p:parent[s]){
   F F0=tr(f,pl[ip[p.p]]);C C0=cp(c,ip[p.p]);
   C target=states[p.s].root;raise(target,states[p.s].adv);
   if(!fully(target))continue;
   for(auto const&g:real[p.t]){
    generated++;
    F result=combine(F0,g.f);
    if(!subsets(result,states[p.s].mask)){rejectedColors++;continue;}
    C cc=fork(C0,g.c);
    if(!meetsDemand(cc,target)){rejectedCuts++;continue;}
    accepted++;add(p.s,result,cc);
   }
  }
  if(k%1000==0)cerr<<"refine "<<k<<" queued "<<Q.size()<<" joins "<<generated<<" no color "<<rejectedColors<<" no cut "<<rejectedCuts<<" roots "<<nRoot<<endl;
  if(Q.size()>1000000)return 7;
 }
 cerr<<"REFINEMENT DONE births "<<ghostCount<<" queued "<<Q.size()<<" actual joins "<<generated<<" no color "<<rejectedColors<<" no cut "<<rejectedCuts<<" accepted "<<accepted<<" roots "<<nRoot<<endl;
}
#endif
