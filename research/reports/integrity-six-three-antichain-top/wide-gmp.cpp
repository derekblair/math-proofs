#include <gmpxx.h>
#define main upstream
#include "fibre.cpp"
#undef main
using Wide=mpz_class;
using Poly=vector<pair<int,Wide>>;
constexpr int RAD=32,LIM=32768;
Wide ff[34],mom[31][LIM],scratch[LIM];
vector<int> sel,vsz;vector<V> literal;
bool balancing(const Wide&C,const Wide&Z){return Z<=3*C&&3*C<=2*Z;}
Wide eval(const Poly&A,int s){Wide Z=0;for(const auto&[a,x]:A)Z+=x*mom[s][a];return Z;}
Wide eval2(const Poly&A,const Poly&B,int s){
 Wide Z=0;for(const auto &[a,x]:A)for(const auto &[b,y]:B)Z+=x*y*mom[s][a+b];return Z;
}
Poly mul(const Poly&A,const Poly&B){
 vector<int> used;Poly C;
 for(const auto &[a,x]:A)for(const auto &[b,y]:B){
  if(!scratch[a+b])used.push_back(a+b);
  scratch[a+b]+=x*y;
 }
 sort(used.rbegin(),used.rend());
 for(int z:used){C.emplace_back(z,move(scratch[z]));scratch[z]=0;}
 return C;
}
Poly divide(const Poly&A,const Poly&B){
 assert(!B.empty());Poly C;auto &[lead,w]=B.front();
 for(const auto &[a,x]:A)scratch[a]=x;
 for(const auto &[a,x]:A)if(scratch[a]){
  assert(a>=lead&&scratch[a]%w==0);
  int e=a-lead;Wide v=scratch[a]/w;C.emplace_back(e,v);
  for(const auto &[b,y]:B){assert(scratch[e+b]>=v*y);scratch[e+b]-=v*y;}
 }
 return C;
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
  Wide q0=ff[a]*ff[b]*ff[c]*ff[d];unsigned q=q0.get_ui();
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
 int scale=ff[D.size()-3].get_ui();literal.push_back(D);types.push_back(pf(D,scale));Wide Z=total(types.back(),D.size()-3);
 vector<Ev>L;
 for(int x=0;x<(int)D.size();x++)for(int y=max(3,x+1);y<(int)D.size();y++){
  if((D[x]>>y&1)||(D[y]>>x&1))continue;
  V A=D;A[y]|=1<<x;auto p=pf(A,scale);
  double u=total(p,D.size()-3).get_d()/Z.get_d();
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
  V X=D;X[y]|=1<<x;L.push_back({x,y,pf(X,ff[X.size()-3].get_ui()),0});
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
int main(int argc,char**argv){
 cfg=atoi(argv[1]);int tests=0;
 ff[0]=1;for(int k=1;k<=33;k++)ff[k]=ff[k-1]*k;
 for(int s=0;s<=30;s++)for(int a=0;a<=s;a++)for(int b=0;b<=s-a;b++)for(int c=0;c<=s-a-b;c++)mom[s][a*1024+32*b+c]=ff[a]*ff[b]*ff[c]*ff[s-a-b-c];
 array<int,3> p={0,1,2};int h=0;
 do{
  for(int z=0;z<729;z++){int a[]={z/81,z/9%9,z%9};if(a[p[0]]<a[p[1]]&&a[p[1]]<a[p[2]])chamberOrder[z]=h;}
  for(int j=0;j<3;j++)AO[h][p[j]]=j;Pfx[0][h++]={{0,1}};
 }while(next_permutation(p.begin(),p.end()));
 ifstream f("major"+to_string(cfg)),input(argv[2]);assert(f&&input);int n,m;f>>n>>m;vsz.resize(n);
 for(int i=0;i<n;i++){int d;f>>d;V D(d);for(int &x:D)f>>x;vsz[i]=d-3;init1(D);}
 for(string l;getline(input,l);){
  int N;istringstream a(l);char c;a>>N>>c;assert(c==':'&&N<=33);
  sel.clear();for(int i;a>>i;)sel.push_back(i);
  assert(sel.size()<24&&accumulate(sel.begin(),sel.end(),3,[&](int s,int i){return s+vsz[i];})==N);
  for(int d=1;d<24;d++)pValid[d]=false;
  if(!win(N)){cerr<<"unresolved "<<l<<endl;return 2;}
  if(++tests%500==0)cerr<<"verified "<<tests<<endl;
 }
 cout<<"terminal GMP exact hits "<<tests<<" wrong majority "<<wrong<<" local probes "<<probes<<" cross "<<crossCount<<endl;
}
