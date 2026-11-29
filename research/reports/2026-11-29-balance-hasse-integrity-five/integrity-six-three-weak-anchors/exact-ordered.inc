#define I FibreI
#define main fibre_main
#include "fibre.cpp"
#undef main
#undef I
using Wide=__uint128_t;
constexpr int RAD=32,LIM=RAD*RAD*RAD;
using Poly=vector<pair<int,uint64_t>>;
uint64_t scratch[LIM]={};
#ifndef MOMMAX
#define MOMMAX 23
#endif
Wide ff[34],mom[MOMMAX+1][LIM]={};
int offs[10][10]={};
Poly snap[11];
int startN=15,endN=26;
uint64_t target=0,exact=0,probe=0,crossProbe=0,misses=0,maxProbe=0;
int histok[34]={};
struct Event{int t,u=-1,x,y;Poly f;double basic;};
vector<Poly> factors;
vector<vector<Event>> events;
vector<V> literal;
unordered_map<int,vector<Event>> crossEvents;
void setup(){
 ff[0]=1;
 for(int i=1;i<=33;i++)ff[i]=ff[i-1]*i;
 for(int s=0;s<=MOMMAX;s++)for(int a=0;a<=s;a++)for(int b=0;b<=s-a;b++)for(int c=0;c<=s-a-b;c++)
  mom[s][(a*RAD+b)*RAD+c]=ff[a]*ff[b]*ff[c]*ff[s-a-b-c];
 snap[0]={{0,1}};
}
int weight(int z){return z/RAD/RAD+z/RAD%RAD+z%RAD;}
Poly norm(const V&D,int scale){
 auto F=fibres(D);Poly P;
 for(int z=0;z<(int)F.size();z++)if(F[z]){
  int A=z/81,B=z/9%9,C=z%9;
  int a=A,b=B-A-1,c=C-B-1,d=D.size()-1-C;
  assert(a>=0&&b>=0&&c>=0&&d>=0);
  uint64_t m=ff[a]*ff[b]*ff[c]*ff[d];
  assert((scale*F[z])%m==0);
  P.emplace_back((a*RAD+b)*RAD+c,(scale*F[z])/m);
 }
 sort(P.begin(),P.end(),greater<pair<int,uint64_t>>());return P;
}
Wide eval(const Poly&A,int s){ assert(0<=s&&s<=MOMMAX);Wide v=0;for(auto [a,x]:A){assert(weight(a)<=s);v+=x*mom[s][a];}return v;}
Wide eval2(const Poly&A,const Poly&B,int s){
 assert(0<=s&&s<=MOMMAX);
 Wide v=0;for(auto [b,y]:B)for(auto [a,x]:A) v+=(Wide)x*y*mom[s][a+b];return v;
}
Poly mul(const Poly&A,const Poly&B){
 Poly out;vector<int> used;
 for(auto [a,x]:A)for(auto [b,y]:B){
  int j=a+b;assert(j<LIM);
  if(!scratch[j])used.push_back(j);
  scratch[j]+=x*y;
 }
 sort(used.begin(),used.end(),greater<int>());
 for(int j:used){out.emplace_back(j,scratch[j]);scratch[j]=0;}
 return out;
}
Poly divide(const Poly&A,const Poly&B){
 assert(!B.empty());auto [k,v]=B.front();
 for(auto [a,x]:A)scratch[a]=x;
 Poly out;
 for(auto [a,x]:A)if(scratch[a]){
  assert(a>=k&&scratch[a]%v==0);
  int b=a-k;uint64_t y=scratch[a]/v;
  out.emplace_back(b,y);
  for(auto [j,w]:B){assert(scratch[b+j]>=y*w);scratch[b+j]-=y*w;}
 }
 return out;
}
Wide count(const Poly &P,int s){return eval(P,s);}
bool balancing(Wide C, Wide Z){return Z<=3*C&&3*C<=2*Z;}
void localinit(const V&D){
 int t=literal.size();literal.push_back(D);auto f=norm(D,6);factors.push_back(f);
 Wide Z=eval(f,D.size()-3);vector<Event> all;
 for(int x=0;x<(int)D.size();x++)for(int y=max(3,x+1);y<(int)D.size();y++){
  if((D[x]>>y&1)||(D[y]>>x&1))continue;
  V B=D;B[y]|=1<<x;auto q=norm(B,6);Wide C=eval(q,D.size()-3);
  all.push_back({t,-1,x,y,move(q),(double)C/(double)Z});
 }
 events.push_back(move(all));
}
const vector<Event>& getCross(int t,int u){
 int key=t*512+u;auto it=crossEvents.find(key);if(it!=crossEvents.end())return it->second;
 const auto&A=literal[t];const auto&B=literal[u];V D=join(A,B);vector<Event> E;
 for(int x=3;x<(int)A.size();x++)for(int y=A.size();y<(int)D.size();y++){
  if((D[x]>>y&1)||(D[y]>>x&1))continue;
  V B0=D;B0[y]|=1<<x;auto p=norm(B0,720);E.push_back({t,u,x,y,move(p),0});
 }
 return crossEvents.emplace(key,move(E)).first->second;
}
// Prefix products built on demand at first evaluation within a subtree;
// the caller invalidates the changed level upon replacing a selected type.
bool valid[11]={true}; 
const Poly& prefix(int r){
 assert(r<=10);
 if(!valid[r]){snap[r]=mul(prefix(r-1),factors[sel[r-1]]);valid[r]=true;}
 return snap[r];
}
bool exactrow(int N){
 const int s=N-3,k=sel.size();const Poly &P=prefix(k);
 Wide Z=eval(P,s);
 assert(Z>0);
 // Approximate coordinates only prioritize exact local tests. First-order
 // interval guess uses exact posterior mean gap lengths from all LE terms.
 long double M[4]={},pref[5]={},g[4];
 for(auto [a,x]:P){
  double w=(long double)x*(long double)mom[s][a];
  int A=a/1024,B=a/32%32,C=a%32;M[0]+=w*(A+1);M[1]+=w*(B+1);M[2]+=w*(C+1);M[3]+=w*(s-A-B-C+1);
 }
 for(int i=0;i<4;i++)g[i]=M[i]/((long double)Z*(s+4)),pref[i+1]=pref[i]+g[i];
 vector<tuple<double,int,int>> Q;
 for(int i=0;i<k;i++){
  int t=sel[i];vector<double> V;
  for(auto &e:events[t]){
   auto moment=[&](const Poly&q){
    double z=0;
    for(auto [a,x]:q){
     int A=a/1024,B=a/32%32,C=a%32;
     double p=x;for(int j=0;j<A;j++)p*=g[0];for(int j=0;j<B;j++)p*=g[1];for(int j=0;j<C;j++)p*=g[2];for(int j=0;j<vsz[t]-A-B-C;j++)p*=g[3];
     z+=p;
    }
    return z;
   };
   double q=moment(e.f)/moment(factors[t]);
   Q.emplace_back(abs(q-.5),i,V.size());V.push_back(q);
  }
 }
 sort(Q.begin(),Q.end());vector<Poly> cache(k);
 uint64_t lp=0;
 for(auto [score,i,j]:Q){
  int t=sel[i];if(cache[i].empty())cache[i]=divide(P,factors[t]);
  ++lp;
  if(balancing(eval2(cache[i],events[t][j].f,s),Z)){
   probe+=lp;maxProbe=max(maxProbe,lp);return true;
  }
 }
 probe+=lp;maxProbe=max(maxProbe,lp);
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
  int t=sel[i],u=sel[j];const auto&E=getCross(t,u);if(E.empty())continue;
  if(cache[i].empty())cache[i]=divide(P,factors[t]);
  Poly A=divide(cache[i],factors[u]);
  for(auto &e:E){crossProbe++;if(balancing(eval2(A,e.f,s),20*Z))return true;}
 }
 return false;
}
