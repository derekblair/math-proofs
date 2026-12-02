#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using U=__uint128_t;
constexpr int D=35, K=10;
struct Term{int a,b; U c;};
using Poly=vector<Term>;
using PairPoly=array<Poly,2>;
struct Type{vector<int>d;vector<int>u;PairPoly p;};
vector<Type> V;
U C[37][37],scratch[D][D];
unordered_map<uint64_t,PairPoly> events;
struct Candidate{int x,y,i,j;double dist;};
PairPoly fibres(const vector<int>&D0){
 int n=D0.size(),N=1<<n,O=N-4;
 int req[1024]={},le[1024]={1};bool ideal[1024]={true};
 for(int x=1;x<N;x++){
  int b=x&-x;req[x]=req[x-b]|D0[__builtin_ctz(b)];ideal[x]=!(req[x]&~x);
  for(int z=x;z;z&=z-1){
   int v=__builtin_ctz(z);if(!(D0[v]&x))le[x]+=le[x^(1<<v)];
  }
 }
 PairPoly PP;
 for(int a0=0;a0<2;a0++){
  int b0=1-a0;int r[9][9]={};
  if(D0[a0]>>b0&1)continue;
  for(int X=O;;X=(X-1)&O){
   if(ideal[X]&&!(D0[a0]&~X)){
    int left=O^X,A=X|(1<<a0);
    for(int Y=left;;Y=(Y-1)&left){
     int Z=A|Y;
     if(ideal[Z]&&!(D0[b0]&~Z)){
      int a=__builtin_popcount(X),b=__builtin_popcount(Y);
      r[a][b]+=le[X]*le[Y]*le[left^Y];
     }
     if(!Y)break;
    }
   }
   if(!X)break;
  }
  for(int a=0;a+2<=n;a++)for(int b=0;a+b+2<=n;b++)if(r[a][b])PP[a0].push_back({a,b,(U)r[a][b]});
 }
 return PP;
}
Poly mul(Poly const&a,int m,Poly const& b,int k){
 vector<pair<int,int>> touched;
 for(auto x:a)for(auto y:b){
  int r=x.a+y.a,s=x.b+y.b;
  U& z=scratch[r][s];if(!z)touched.push_back({r,s});
  z+=x.c*y.c*C[r][y.a]*C[s][y.b]*C[m+k-r-s][k-y.a-y.b];
 }
 Poly o;o.reserve(touched.size());
 for(auto [a,b]:touched){o.push_back({a,b,scratch[a][b]});scratch[a][b]=0;}
 return o;
}
U eval(Poly const&a,int m,Poly const& b,int k){
 U out=0;
 for(auto x:a)for(auto y:b){
  int r=x.a+y.a,s=x.b+y.b;
  out+=x.c*y.c*C[r][y.a]*C[s][y.b]*C[m+k-r-s][k-y.a-y.b];
 }
 return out;
}
const PairPoly& event(int a,int b,int x,int y){
 uint64_t key=((uint64_t)a<<24)|((uint64_t)b<<8)|(x<<4)|y;
 auto it=events.find(key);if(it!=events.end())return it->second;
 auto p=V[a].d;
 if(a!=b){
  int s=p.size()-2;
  auto lift=[&](int k){return (k&3)|((k&~3)<<s);};
  const auto&q=V[b].d;
  p[0]|=lift(q[0]);p[1]|=lift(q[1]);for(int i=2;i<(int)q.size();i++)p.push_back(lift(q[i]));
  y+=s;
 }
 p[y]|=1<<x;
 auto e=fibres(p);
 return events.emplace(key,move(e)).first->second;
}
bool balanced(U w,U n){
 U q=n/3,r=n%3;
 return q+(r!=0)<=w&&w<=2*q+(2*r)/3;
}
using Mask=array<uint64_t,K>;
vector<Mask> adj;
vector<int> F,last,sizes={0};
vector<PairPoly> keep={PairPoly{Poly{{0,0,1}},Poly{{0,0,1}}}};
int pairHit=0,miss=0,probe=0,maxprobe=0,wrong=0,anch=0;
uint64_t nodes=0,vgc=0,low=0,cap=120000000,start=0;
int mx=2,depth=0;
bool test(){
 int n=F.size(),common=0;
 assert(n<10);
 while(common<(int)last.size()&&common<n&&F[common]==last[common])common++;
 keep.resize(common+1);sizes.resize(common+1);
 for(int i=common;i<n;i++){
  const auto&t=V[F[i]];int s=t.d.size()-2;
  PairPoly Q;
  for(int o=0;o<2;o++)Q[o]=mul(keep.back()[o],sizes.back(),t.p[o],s);
  keep.push_back(move(Q));sizes.push_back(sizes.back()+s);
 }
 last=F;int S=sizes.back();
 U W[2]={};long double g[2][3]={};
 for(int o=0;o<2;o++)for(auto t:keep.back()[o]){
   W[o]+=t.c;g[o][0]+=(long double)t.c*(t.a+1);g[o][1]+=(long double)t.c*(t.b+1);g[o][2]+=(long double)t.c*(S-t.a-t.b+1);
 }
 U Z=W[0]+W[1];assert(W[0]&&W[1]&&Z>W[0]&&Z>W[1]);
 if(balanced(W[0],Z)){anch++;return true;}
 if(W[0]<Z/3+(Z%3!=0)){wrong++;return true;}
 double pos[2][4]={};
 for(int o=0;o<2;o++)for(int j=0;j<3;j++)pos[o][j+1]=pos[o][j]+g[o][j]/((long double)W[o]*(S+3));
 vector<Candidate> Q;
 double mean[10][6]={},ma[2]={};
 for(int o=0;o<2;o++){
  double w=(long double)W[o]/(long double)Z;
  for(int a=0;a<2;a++)ma[a]+=w*pos[o][1+(a^o)];
  for(int i=0;i<n;i++){
   const auto&t=V[F[i]];
   for(int x=2;x<(int)t.d.size();x++){
    int lo=0,hi=3,anc=__builtin_popcount(t.d[x]&~3),desc=__builtin_popcount(t.u[x]&~3);
    for(int a=0;a<2;a++){if(t.d[x]>>a&1)lo=max(lo,1+(a^o));if(t.u[x]>>a&1)hi=min(hi,1+(a^o));}
    mean[i][x]+=w*(pos[o][lo]+(pos[o][hi]-pos[o][lo])*(1.0+anc)/(2.0+anc+desc));
   }
  }
 }
 for(int i=0;i<n;i++){
  const auto&t=V[F[i]];
  for(int x=0;x<(int)t.d.size();x++)for(int y=max(2,x+1);y<(int)t.d.size();y++)
   if(!(t.d[y]>>x&1)&&!(t.u[y]>>x&1)){
    double a=x<2?ma[x]:mean[i][x];
    Q.push_back({x,y,i,i,abs(a-mean[i][y])});
   }
  for(int j=i+1;j<n;j++)for(int x=2;x<(int)t.d.size();x++)for(int y=2;y<(int)V[F[j]].d.size();y++){
   const auto&v=V[F[j]];
   if((t.d[x]&v.u[y]&3)||(t.u[x]&v.d[y]&3))continue;
   Q.push_back({x,y,i,j,abs(mean[i][x]-mean[j][y])});
  }
 }
 sort(Q.begin(),Q.end(),[](auto a,auto b){return a.dist<b.dist;});
 int probes=0;
 map<pair<int,int>,pair<PairPoly,int>> cache;
 for(auto [x,y,i,j,_]:Q){
  probes++;probe++;
  auto key=pair{i,j};auto p=cache.find(key);
  if(p==cache.end()){
   PairPoly R{Poly{{0,0,1}},Poly{{0,0,1}}};int s=0;
   for(int k=0;k<n;k++)if(k!=i&&k!=j){
    auto&T=V[F[k]];int r=T.d.size()-2;
    for(int o=0;o<2;o++)R[o]=mul(R[o],s,T.p[o],r);
    s+=r;
   }
   p=cache.emplace(key,make_pair(move(R),s)).first;
  }
  const auto&[R,w]=p->second;const auto&G=event(F[i],F[j],x,y);
  U B=eval(R[0],w,G[0],S-w)+eval(R[1],w,G[1],S-w);
  if(balanced(B,Z)){pairHit++;maxprobe=max(maxprobe,probes);return true;}
 }
 miss++;cerr<<"unresolved ";for(int i:F)cerr<<i<<" ";cerr<<endl;return false;
}
bool verygood(const uint64_t*D0,const uint64_t*U0,int n){
 uint64_t D[64],U[64],C0[64];assert(n<64);
 for(int i=0;i<n;i++){
  D[i]=D0[i];U[i]=U0[i];
  if(i>=2){
   if(D0[i]&1)D[i]|=D0[0];if(D0[i]&2)D[i]|=D0[1];
   if(U0[i]&1)U[i]|=U0[0];if(U0[i]&2)U[i]|=U0[1];
  }
  C0[i]=D[i]|U[i]|1ull<<i;
 }
 auto chain=[&](uint64_t x){
  for(auto y=x;y;y&=y-1)if(x&~C0[__builtin_ctzll(y)])return false;
  return true;
 };
 for(int i=0;i<n;i++)for(auto S=((1ull<<n)-1)&~((2ull<<i)-1)&~C0[i];S;S&=S-1){
  int j=__builtin_ctzll(S);
  if(D[i]==D[j]&&chain(U[i]&~U[j])&&chain(U[j]&~U[i]))return true;
  if(U[i]==U[j]&&chain(D[i]&~D[j])&&chain(D[j]&~D[i]))return true;
 }
 return false;
}
void scan(Mask A,int n,uint64_t*D0,uint64_t*U0){
 if(nodes>=cap||miss)return;
 nodes++;mx=max(mx,n);depth=max(depth,(int)F.size());
 if(nodes>start){
  if(n<=14)low++;
  else if(verygood(D0,U0,n))vgc++;
  else if(!test())return;
 }
 if(nodes%1000000==0)cout<<"progress "<<nodes<<" high-vg "<<vgc<<" anchor "<<anch<<" wrong "<<wrong<<" pair "<<pairHit<<" cache "<<events.size()<<endl;
 for(int z=0;z<K;z++)while(A[z]){
  int i=64*z+__builtin_ctzll(A[z]);A[z]&=A[z]-1;
  Mask B;for(int j=0;j<K;j++)B[j]=A[j]&adj[i][j];
  auto& T=V[i];int r=T.d.size()-2;
  auto lift=[&](uint64_t x){return (x&3)|((x&~3)<<(n-2));};
  auto d0=D0[0],d1=D0[1],u0=U0[0],u1=U0[1];
  D0[0]|=lift(T.d[0]);D0[1]|=lift(T.d[1]);U0[0]|=lift(T.u[0]);U0[1]|=lift(T.u[1]);
  for(int k=2;k<r+2;k++){D0[n+k-2]=lift(T.d[k]);U0[n+k-2]=lift(T.u[k]);}
  F.push_back(i);scan(B,n+r,D0,U0);F.pop_back();
  D0[0]=d0;D0[1]=d1;U0[0]=u0;U0[1]=u1;
  if(nodes>=cap||miss)return;
 }
}
int main(int argc,char**argv){
 if(argc>1)cap=stoull(argv[1]);
 if(argc>2)start=stoull(argv[2]);
 assert(cap>start);
 string root="";
 ifstream in(root+"edgebase0.txt"),b(root+"edgemajority0.txt");
 int L,K0,M,k;in>>L>>K0;b>>M>>k;assert(L==M&&L<=640);V.resize(L);adj.resize(L);
 Mask A{};
 for(int j=0;j<L;j++){
  bool ok;b>>ok;if(ok)A[j/64]|=1ull<<(j%64);
  int n;in>>n;auto&T=V[j];T.d.resize(n);T.u.resize(n);
  for(int&i:T.d)in>>i;for(int a=0;a<n;a++)for(int z=0;z<n;z++)if(T.d[a]>>z&1)T.u[z]|=1<<a;
  T.p=fibres(T.d);
 }
 int i,j;while(b>>i>>j)adj[i][j/64]|=1ull<<(j%64);
 for(int n=0;n<37;n++){C[n][0]=C[n][n]=1;for(int i=1;i<n;i++)C[n][i]=C[n-1][i-1]+C[n-1][i];}
 uint64_t D[64]={},U0[64]={};scan(A,2,D,U0);
 cout<<"start "<<start<<" nodes "<<nodes<<" max "<<mx<<" depth "<<depth<<" <=14 "<<low<<" vg "<<vgc<<" anchor "<<anch<<" wrong "<<wrong<<" pair "<<pairHit<<" miss "<<miss<<" probes "<<probe<<" maxprobe "<<maxprobe<<" cache "<<events.size()<<endl;
}