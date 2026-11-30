#define MOMMAX 27
#define ORDERED_AUDIT
#include "exact-ordered.cpp"
#define SIG_NO_DRIVER
namespace Sg{
#include "signature-bound.cpp"
#include "signature-ext.inc"
}
using PF=array<Poly,6>;
int chamberOrder[729]={};
array<int,3> AO[6];int cfg=1,capN=16;
vector<PF> types;
struct Ev{int x,y;PF p;double p0;};
vector<vector<Ev>> event;
unordered_map<int,vector<Ev>> joints;
PF Pfx[24];
bool pValid[24]={true};
uint64_t cases=0,hit=0,wrong=0,probes=0,crossCount=0;
PF pf(const V&D,int s){
 auto F=fibres(D);PF A;
 for(int z=0;z<729;z++)if(F[z]){
  array<int,3> p={z/81,z/9%9,z%9};sort(p.begin(),p.end());
  int a=p[0],b=p[1]-a-1,c=p[2]-p[1]-1,d=D.size()-1-p[2];
  assert(a>=0&&b>=0&&c>=0&&d>=0);
  uint64_t q=ff[a]*ff[b]*ff[c]*ff[d];
  assert((s*F[z])%q==0);
  A[chamberOrder[z]].emplace_back(a*1024+b*32+c,(s*F[z])/q);
 }
 for(auto &x:A)sort(x.rbegin(),x.rend());
 return A;
}
Wide total(const PF&A,int s){
 Wide w=0;for(const auto &a:A)w+=eval(a,s);return w;
}
Wide condition(const PF&A,const PF&B,int s){
 Wide w=0;for(int j=0;j<6;j++)w+=eval2(A[j],B[j],s);return w;
}
PF pi(const PF&A,const PF&B){
 PF C;for(int j=0;j<6;j++)C[j]=mul(A[j],B[j]);return C;
}
PF divideP(const PF&A,const PF&B){
 PF C;
 for(int j=0;j<6;j++)if(!A[j].empty())C[j]=divide(A[j],B[j]);
 return C;
}
const PF& pre(int d){
 if(!pValid[d])Pfx[d]=pi(pre(d-1),types[sel[d-1]]),pValid[d]=true;
 return Pfx[d];
}
void init1(const V&D){
 int scale=ff[D.size()-3];literal.push_back(D);types.push_back(pf(D,scale));Wide Z=total(types.back(),D.size()-3);
 vector<Ev>L;
 for(int x=0;x<(int)D.size();x++)for(int y=max(3,x+1);y<(int)D.size();y++){
  if((D[x]>>y&1)||(D[y]>>x&1))continue;
  V A=D;A[y]|=1<<x;auto p=pf(A,scale);
  double u=(double)total(p,D.size()-3)/(double)Z;
  L.push_back({x,y,move(p),abs(.5-u)});
 }
 event.push_back(move(L));
}
const vector<Ev>& jnt(int t,int u){
 auto k=t*512+u;auto f=joints.find(k);if(f!=joints.end())return f->second;
 const auto &A=literal[t],&B=literal[u];V D=join(A,B);
 vector<Ev> L;
 for(int x=3;x<(int)A.size();x++)for(int y=A.size();y<(int)D.size();y++){
  if((D[x]>>y&1)||(D[y]>>x&1))continue;
  V X=D;X[y]|=1<<x;L.push_back({x,y,pf(X,ff[X.size()-3]),0});
 }
 return joints.emplace(k,move(L)).first->second;
}
bool win(int n){
 const auto &P=pre(sel.size());int s=n-3,k=sel.size();Wide Z=total(P,s);assert(Z>0);
 // Chambers lexicographically: 012, 021, 102, 120, 201, 210.
 auto Pmaj=cfg==2?array<int,3>{0,2,1}:array<int,3>{0,1,2};
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
  int x=Pmaj[a],y=Pmaj[b];Wide h=0;
  for(int c=0;c<6;c++)if(AO[c][x]<AO[c][y])h+=eval(P[c],s);
  if(balancing(h,Z))return true;
  if(3*h<Z){wrong++;return true;}
 }
 vector<tuple<double,int,int>> L;
 for(int j=0;j<k;j++)for(int e=0;e<(int)event[sel[j]].size();e++)L.emplace_back(event[sel[j]][e].p0,j,e);
 sort(L.begin(),L.end());
 vector<PF> cache(k);vector<bool> made(k);
 auto quot=[&](int i)->const PF&{if(!made[i])cache[i]=divideP(P,types[sel[i]]),made[i]=true;return cache[i];};
 for(auto [priority,i,e]:L){
  probes++;
  if(balancing(condition(quot(i),event[sel[i]][e].p,s),Z))return true;
 }
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
  auto&E=jnt(sel[i],sel[j]);if(E.empty())continue;
  auto Q=divideP(quot(i),types[sel[j]]);
  for(auto &e:E){
   crossCount++;
   if(balancing(condition(Q,e.p,s),(ff[vsz[sel[i]]+vsz[sel[j]]]/(ff[vsz[sel[i]]]*ff[vsz[sel[j]]]))*Z))return true;
  }
 }
 return false;
}
uint64_t oldu=0,oldc=0,rr=0,bound=300000000,start=0;
int cutN=30,lowN=21,rootLo=0,rootHi=INT_MAX;
vector<int> jumpPath;bool reached=true;uint64_t wideCount=0;ofstream wideLog;
Sg::B bad[67][67]{},badD[67][67]{},badU[67][67]{};
vector<array<int,67>> exD,exU;
uint64_t envelopeOnly=0;
vector<vector<Sg::B>> mates;
uint64_t forwardRemoved=0;
void restrictFuture(Sg::B &C,const vector<uint32_t>&old,const vector<uint32_t>&now){
 for(int j=0;j<(int)now.size();j++){
  int t=Sg::path[j];
  if(j<(int)old.size()&&now[j]==old[j])continue;
  uint32_t v=now[j];
  if(v==(1u<<mates[t].size())-1)continue; // typed nonempty edge already required
  Sg::B P{};
  for(auto r=v;r;r&=r-1){
   const auto &A=mates[t][__builtin_ctz(r)];
   for(int k=0;k<Sg::K;k++)P[k]|=A[k];
  }
  for(int k=0;k<Sg::K;k++){
   forwardRemoved+=__builtin_popcountll(C[k]&~P[k]);
   C[k]&=P[k];
  }
 }
}
uint64_t stableHit=0,stables[64]={};
void initStable(){
 const int NV=X.size();exD.resize(NV);exU.resize(NV);
 for(int t=0;t<NV;t++){
  auto &A=exD[t],&Z=exU[t];
  const auto& Q=X[t];
  for(int j=0;j<3;j++)A[j]=Q.d[j]&~7,Z[j]=Q.u[j]&~7;
  for(int d=0;d<8;d++)for(int u=0;u<8;u++){
   int k=3+8*d+u;
   for(int j=0;j<3;j++){
    if(d>>j&1)A[k]|=A[j];
    if(u>>j&1)Z[k]|=Z[j];
   }
  }
  for(int i=0;i<67;i++)for(int j=0;j<67;j++)
  {
   if(A[i]!=A[j])Sg::set1(badD[i][j],t);
   if(Z[i]!=Z[j])Sg::set1(badU[i][j],t);
   if(A[i]!=A[j]||Z[i]!=Z[j])Sg::set1(bad[i][j],t);
  }
 }
}
bool stable(const uint64_t *D0,const uint64_t *U0,int n,const Sg::B &future){
 uint64_t D[64],U[64],C[64];int forms[64];
 for(int i=0;i<n;i++){
  D[i]=D0[i];U[i]=U0[i];
  if(i<3)forms[i]=i;
  else{
   forms[i]=3+8*(D0[i]&7)+(U0[i]&7);
   for(int j=0;j<3;j++){
    if(D0[i]>>j&1)D[i]|=D0[j];
    if(U0[i]>>j&1)U[i]|=U0[j];
   }
  }
  C[i]=D[i]|U[i]|1ull<<i;
 }
 auto chain=[&](uint64_t x){for(auto z=x;z;z&=z-1)if(x&~C[__builtin_ctzll(z)])return false;return true;};
 auto intersect=[&](const Sg::B&M){uint64_t h=0;for(int v=0;v<Sg::K;v++)h|=M[v]&future[v];return h!=0;};
 auto addedChain=[&](int f,int g,uint64_t old,bool up)->bool{
  auto &disagreement=up?badU:badD;
  uint64_t former=0;
  for(int l=0;l<Sg::K;l++)for(auto S=future[l]&disagreement[f][g][l];S;S&=S-1){
   int t=l*64+__builtin_ctzll(S);auto &T=X[t];
   int part=up?(exU[t][f]&~exU[t][g]):(exD[t][f]&~exD[t][g]);
   uint64_t later=0;
   for(int J=part;J;J&=J-1){
    int v=__builtin_ctz(J);assert(v>=3);
    if(part&~(T.d[v]|T.u[v]|1ull<<v))return false;
    int d=T.d[v]&7,u=T.u[v]&7;
    for(auto z=old;z;z&=z-1){
     int w=__builtin_ctzll(z);
     if(w<3){if(!((d|u)>>w&1))return false;}
     else if(!((u&D0[w]&7)||(d&U0[w]&7)))return false;
    }
    for(auto z=former;z;z&=z-1){
     int w=__builtin_ctzll(z);
     if(!((u&(w/8))||(d&(w%8))))return false;
    }
    later|=1ull<<(8*d+u);
   }
   former|=later;
  }
  return true;
 };
 for(int i=0;i<n;i++)for(auto Z=((1ull<<n)-1)&~((2ull<<i)-1)&~C[i];Z;Z&=Z-1){
  int j=__builtin_ctzll(Z);
  int f=forms[i],g=forms[j];
  if(D[i]==D[j]&&!intersect(badD[f][g])&&chain(U[i]&~U[j])&&chain(U[j]&~U[i])
    &&addedChain(f,g,U[i]&~U[j],true)&&addedChain(g,f,U[j]&~U[i],true)){
     envelopeOnly+=intersect(bad[f][g]);return true;
  }
  if(U[i]==U[j]&&!intersect(badU[f][g])&&chain(D[i]&~D[j])&&chain(D[j]&~D[i])
    &&addedChain(f,g,D[i]&~D[j],false)&&addedChain(g,f,D[j]&~D[i],false)){
     envelopeOnly+=intersect(bad[f][g]);return true;
  }
 }
 return false;
}
Sg::B byWeight[4]{};
uint64_t floorPrunes=0,floorColour=0;
int upperWeight(const Sg::B &C){
 int r=0;
 for(int z=0;z<Sg::K;z++)for(int k=1;k<=3;k++)r+=k*__builtin_popcountll(C[z]&byWeight[k][z]);
 return r;
}
bool colourCanReach(Sg::B C,int need){
 // Greedily partition remaining vertices into independent classes. A true
 // extension intersects each in at most one type. Max per class is safe.
 int w=0;
 for(int u;(u=Sg::pop(C))>=0;){
  auto R=C;int cw=0;
  for(int v;(v=Sg::pop(R))>=0;){
   Sg::clr(C,v);Sg::clr(R,v);cw=max(cw,vsz[v]);
   for(int z=0;z<Sg::K;z++)R[z]&=~Sg::G[v][z];
  }
  w+=cw;if(w>=need)return true;
 }
 return false;
}
void walk(Sg::B C,int n,const vector<uint32_t>&dom,uint64_t*D,uint64_t*U){
 if(calls>=bound)return;
 bool spine=!reached;
 if(spine){
  assert(sel.size()<=jumpPath.size());
  if(sel.size()==jumpPath.size()){
   assert(sel==jumpPath);reached=true;calls=start;
  }
 }else{calls++;hist[n]++;}
 // Exact earlier high prefix reached path [1,34,...], so prove all
 // remaining n21–30 families (type0 and type1 second<34 already covered).
 if(sel.size()==1&&sel[0]==1)for(int i=0;i<34;i++)Sg::clr(C,i);
 if(n<lowN){
  int need=lowN-n;
  if(upperWeight(C)<need){++floorPrunes;return;}
  if(need>=3&&!colourCanReach(C,need)){++floorColour;return;}
 }
 bool good=stable(D,U,n,C);
 if(!spine&&good){++stableHit;++stables[n];}
 if(!spine&&!good&&n>=lowN&&calls>start){
  int q=quick(D,U,n);
  if(q==1)oldu++;
  else if(q==2)oldc++;
  else if(n>30){wideCount++;wideLog<<n<<":";for(int i:sel)wideLog<<" "<<i;wideLog<<"\n";}
  else {
   cases++;
   if(win(n))hit++;
   else{cerr<<"unresolved "<<n<<":";for(int i:sel)cerr<<" "<<i;cerr<<endl;exit(2);}
  }
 }
 if(!spine&&calls%1000000==0){
  cerr<<"prefix "<<calls<<" forward "<<forwardRemoved<<" env "<<envelopeOnly<<" stable "<<stableHit<<" exact "<<cases<<" wrong "<<wrong<<" vg "<<oldu<<" local "<<probes<<" cross "<<crossCount<<" path";
  for(int i:sel)cerr<<" "<<i;cerr<<endl;
 }
 if(good)return;
 for(int j=0;j<Sg::K;j++)while(C[j]){
  int i=64*j+__builtin_ctzll(C[j]);Sg::clr(C,i);
  if(!reached&&i!=jumpPath[sel.size()])continue;
  if(n+vsz[i]>cutN || (sel.empty()&&(i<rootLo||i>=rootHi)))continue;
  Sg::B R;for(int z=0;z<Sg::K;z++)R[z]=C[z]&Sg::G[i][z];
  Sg::path.push_back(i);
  auto d=dom;d.push_back((1u<<Sg::opt[i].size())-1);
  if(Sg::extend_only_new(d)){
   restrictFuture(R,dom,d);
   auto &T=X[i];
   auto lift=[&](uint64_t x){return (x&7)|((x&~7)<<(n-3));};
   uint64_t oldD[3],oldU[3];
   for(int a=0;a<3;a++)oldD[a]=D[a],oldU[a]=U[a],D[a]|=lift(T.d[a]),U[a]|=lift(T.u[a]);
   for(int a=3;a<(int)T.d.size();a++)D[n+a-3]=lift(T.d[a]),U[n+a-3]=lift(T.u[a]);
   sel.push_back(i);assert(sel.size()<24);pValid[sel.size()]=false;
   walk(R,n+vsz[i],d,D,U);sel.pop_back();
   for(int a=0;a<3;a++)D[a]=oldD[a],U[a]=oldU[a];
  }else rr++;
  Sg::path.pop_back();if(calls>=bound)return;
 }
}
#ifndef SIGEXACT_NO_DRIVER
#ifndef STABLE_NO_MAIN
int main(int argc,char**argv){
 if(argc>1)bound=stoull(argv[1]);if(argc>2)cutN=atoi(argv[2]);if(argc>3)start=stoull(argv[3]);if(argc>4)lowN=atoi(argv[4]);if(argc>5)cfg=atoi(argv[5]);assert(cfg>=0&&cfg<=3&&cutN<=50);
 if(argc>6)rootLo=atoi(argv[6]);if(argc>7)rootHi=atoi(argv[7]);
 if(argc>8){
  istringstream p(argv[8]);for(int i;p>>i;)jumpPath.push_back(i);
  assert(!jumpPath.empty()&&0<start&&start<bound);reached=false;
 }
 wideLog.open("wide"+to_string(cfg)+".txt");assert(wideLog);
 setup();
 array<int,3> p={0,1,2};int h=0;
 do{
  for(int z=0;z<729;z++){int a[]={z/81,z/9%9,z%9};if(a[p[0]]<a[p[1]]&&a[p[1]]<a[p[2]])chamberOrder[z]=h;}
  for(int j=0;j<3;j++)AO[h][p[j]]=j;Pfx[0][h++]={{0,1}};
 }while(next_permutation(p.begin(),p.end()));
 ifstream f("major"+to_string(cfg)),g("signature"+to_string(cfg));assert(f&&g);int nv,m,n2,m2;f>>nv>>m;g>>n2>>m2;assert(nv==n2&&m==m2);
 vsz.resize(nv);X.resize(nv);Sg::n=nv;Sg::G.resize(nv);Sg::W.resize(nv);Sg::opt.resize(nv);mates.resize(nv);
 Sg::rIndex.assign(nv*nv,-1);hist.resize(55);
 Sg::B C={};
 for(int i=0;i<nv;i++){
   int d,a,z;f>>d;V Q(d);for(int &x:Q)f>>x;g>>a>>z;assert(a==d-3&&z<32);
   vsz[i]=a;assert(a>=1&&a<=3);Sg::set1(byWeight[a],i);Sg::opt[i].resize(z);mates[i].resize(z);for(int &x:Sg::opt[i])g>>x;
   init1(Q);X[i].d=vector<uint64_t>(Q.begin(),Q.end());auto &up=X[i].u;up.resize(d);
   for(int x=0;x<d;x++)for(int y=0;y<d;y++)if(Q[x]>>y&1)up[y]|=1ull<<x;
   if(z)Sg::set1(C,i);
 }
 int rows=0;
 for(int i,j,h;g>>i>>j>>h;){
  rows++;if(!h)continue;
  Sg::set1(Sg::G[i],j);Sg::set1(Sg::G[j],i);
  auto &x=Sg::opt[i],&y=Sg::opt[j];Sg::Rel R;R.x.resize(x.size());R.y.resize(y.size());
  for(int a,b;h--;){
   g>>a>>b;a=lower_bound(x.begin(),x.end(),a)-x.begin();b=lower_bound(y.begin(),y.end(),b)-y.begin();
   assert(a<(int)x.size()&&b<(int)y.size());R.x[a]|=1u<<b;R.y[b]|=1u<<a; Sg::set1(mates[i][a],j);Sg::set1(mates[j][b],i);
  }
  Sg::rIndex[i*nv+j]=Sg::rIndex[j*nv+i]=Sg::rel.size();Sg::rel.push_back(move(R));
 }
 assert(rows==m);
 initStable();
 uint64_t D[64]={0,(uint64_t)(cfg==1||cfg==2),(uint64_t)(cfg==3?3:0)},U[64]={(uint64_t)(cfg==3?4:(cfg==0?0:2)),(uint64_t)(cfg==3?4:0),0};
 walk(C,3,{},D,U);assert(reached);
 cout<<"calls "<<calls<<" capped "<<(calls==bound)<<" forward "<<forwardRemoved<<" env "<<envelopeOnly<<" stable "<<stableHit<<" exact "<<cases<<" hits "<<hit<<" wrong "<<wrong<<" vg "<<oldu<<" chain "<<oldc<<" wide "<<wideCount<<" rejects "<<rr<<" floor bitmap "<<floorPrunes<<" floor colour "<<floorColour<<" local probes "<<probes<<" cross probes "<<crossCount<<endl;
 for(int i=3;i<=cutN;i++)cout<<" "<<i<<":"<<hist[i];cout<<endl;
}
#endif
#endif
