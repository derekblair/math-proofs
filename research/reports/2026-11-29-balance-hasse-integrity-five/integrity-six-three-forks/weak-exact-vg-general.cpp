#define ORDERED_AUDIT
#include "exact-ordered.cpp"
using PF=array<Poly,6>;
int chamberOrder[729]={};
uint64_t vgHit=0,chainHit=0,skip0=0,cap=UINT64_MAX;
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
  V X=D;X[y]|=1<<x;L.push_back({x,y,pf(X,720),0});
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
   if(balancing(condition(Q,e.p,s),(720/(ff[vsz[sel[i]]]*ff[vsz[sel[j]]]))*Z))return true;
  }
 }
 return false;
}
constexpr int WK=9;
using WB=array<uint64_t,WK>;
vector<WB> GX;
void go(WB C,int n,uint64_t*D,uint64_t*U){
 if(calls>=cap)return;
 calls++;
 if(n>=15&&calls>skip0){
  int q=quick(D,U,n);
  if(q==1)vgHit++;else if(q==2)chainHit++;else{
  cases++;if(win(n)){hit++;}else{
   cerr<<"unresolved "<<n<<":";for(int i:sel)cerr<<" "<<i;cerr<<endl;
   exit(2);
  }}
 }
 if(calls%1000000==0)cerr<<"prefix "<<calls<<" exact "<<cases<<" wrong "<<wrong<<" vg "<<vgHit<<" cross "<<crossCount<<endl;
 for(int j=0;j<WK;j++)while(C[j]){
  int i=64*j+__builtin_ctzll(C[j]);C[j]&=C[j]-1;
  if(n+vsz[i]>capN)continue;
  WB N0={};for(int q=0;q<WK;q++)N0[q]=C[q]&GX[i][q];
  const auto &T=X[i];auto lift=[&](uint64_t x){return (x&7)|((x&~7)<<(n-3));};
  uint64_t oldD[3],oldU[3];
  for(int j=0;j<3;j++)oldD[j]=D[j],oldU[j]=U[j],D[j]|=lift(T.d[j]),U[j]|=lift(T.u[j]);
  for(int j=3;j<(int)T.d.size();j++)D[n+j-3]=lift(T.d[j]),U[n+j-3]=lift(T.u[j]);
  sel.push_back(i);pValid[sel.size()]=false;
  go(N0,n+vsz[i],D,U);sel.pop_back();
  for(int j=0;j<3;j++)D[j]=oldD[j],U[j]=oldU[j];
  if(calls>=cap)return;
 }
}
int main(int argc,char**argv){
 if(argc>1)cfg=atoi(argv[1]);if(argc>2)capN=atoi(argv[2]);if(argc>3)cap=stoull(argv[3]);if(argc>4)skip0=stoull(argv[4]);assert(capN<=26);setup();
 array<int,3> p={0,1,2};int h=0;
 do{
  for(int z=0;z<729;z++){int a[]={z/81,z/9%9,z%9};if(a[p[0]]<a[p[1]]&&a[p[1]]<a[p[2]])chamberOrder[z]=h;}
  for(int j=0;j<3;j++)AO[h][p[j]]=j;Pfx[0][h++]={{0,1}};
 }while(next_permutation(p.begin(),p.end()));
 ifstream f("weak"+to_string(cfg)+"-N"+to_string(capN));assert(f);int n,m;f>>n>>m;assert(n<=64*WK);GX.resize(n);vsz.resize(n);X.resize(n);WB C={};
 for(int i=0;i<n;i++){int d;f>>d;V Q(d);for(int &x:Q)f>>x;vsz[i]=d-3;init1(Q);
 X[i].d=vector<uint64_t>(Q.begin(),Q.end());X[i].u.resize(d);
 for(int a=0;a<d;a++)for(int b=0;b<d;b++)if(Q[a]>>b&1)X[i].u[b]|=1ull<<a;
 C[i/64]|=1ull<<(i%64);}
 for(int i,j;f>>i>>j;)GX[i][j/64]|=1ull<<(j%64);
 uint64_t D[64]={0,(uint64_t)(cfg==1||cfg==2),(uint64_t)(cfg==3?3:0)},U[64]={(uint64_t)(cfg==3?4:(cfg==0?0:2)),(uint64_t)(cfg==3?4:0),0};go(C,3,D,U);
 cout<<"all "<<calls<<" capped "<<(calls==cap)<<" vg "<<vgHit<<" chain "<<chainHit<<" exact "<<cases<<" hits "<<hit<<" wrong majority "<<wrong<<" local probes "<<probes<<" cross probes "<<crossCount<<endl;
}
