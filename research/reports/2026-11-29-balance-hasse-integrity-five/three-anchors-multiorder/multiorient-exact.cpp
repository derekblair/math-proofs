#include <array>
#include <vector>
#include <utility>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <fstream>
#include <algorithm>
#include <cmath>
using namespace std;
using U=__uint128_t;
constexpr int D=25,P=D*D*D;
constexpr int MAXM=14,MAXL=6;
using A=array<int,2>;
struct Opt {A g; int shift,coef;};
struct Type {int size; U adj; array<vector<Opt>,MAXL> opts;};
struct Poly {vector<pair<int,uint64_t>> terms;};
using Term=array<Poly,MAXL>;
array<array<U,P>,D> moment;
array<uint64_t,P> tmp{};
array<int,4> unit={1,D,D*D,0};
vector<Type> types;
vector<int> picked;
int m,L;
array<array<int,3>,MAXL> pos;
array<int,3> maj;
int total=0,high=0,anchorHit=0,wrongMajority=0,hit=0,miss=0,maxn=0;
uint64_t probes=0;
ofstream residue;
Poly multiply(const Poly&Q,const vector<Opt>&A){
 vector<int> used;used.reserve(1200);
 for(auto o:A)for(auto [k,v]:Q.terms){
  int t=k+o.shift;if(!tmp[t])used.push_back(t);tmp[t]+=v*o.coef;
 }
 Poly out;out.terms.reserve(used.size());
 for(int k:used){out.terms.push_back({k,tmp[k]});tmp[k]=0;}
 return out;
}
bool balanced(U x,U n){return n<=3*x&&3*x<=2*n;}
Poly sorted(Poly p){sort(p.terms.rbegin(),p.terms.rend());return p;}
Poly divide(const Poly&P0,const vector<Opt>&A){
 int lead=-1,cl=0;
 for(auto o:A)if(o.shift>lead){lead=o.shift;cl=o.coef;}
 assert(lead>=0);
 for(auto [k,v]:P0.terms)tmp[k]=v;
 Poly D0;
 for(auto [k,v]:P0.terms){
  if(!tmp[k])continue;
  assert(k>=lead&&tmp[k]%cl==0);
  auto q=tmp[k]/cl;int j=k-lead;
  D0.terms.push_back({j,q});
  for(auto o:A){assert(tmp[j+o.shift]>=q*o.coef);tmp[j+o.shift]-=q*o.coef;}
 }
 for(auto [k,v]:P0.terms)assert(!tmp[k]);
 return D0;
}
int slope(int T,const Opt&o,int a){
 return T==2&&o.g[0]==o.g[1]?(a?1:-1):0;
}
int before6(int A,const Opt&a,int i,int B,const Opt&b,int j){
 if(a.g[i]!=b.g[j])return a.g[i]<b.g[j]?6:0;
 int l=slope(A,a,i),r=slope(B,b,j);
 if(l==r)return 3;
 if(l<r)return l==-1&&r==1?5:4;
 return l==1&&r==-1?1:2;
}
U eval(const Poly&Q,int s,int d=0){
 U z=0;for(auto [k,x]:Q.terms)z+=x*moment[s][k+d];return z;
}
struct Cand {int x,i,y,j;double d;};
void visit(const Term&Q,int s){
 array<U,MAXL> W{};U Z=0;
 for(int o=0;o<L;o++){W[o]=eval(Q[o],s);Z+=W[o];assert(W[o]>0);}
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
  U w=0;for(int o=0;o<L;o++)if(pos[o][maj[i]]<pos[o][maj[j]])w+=W[o];
  if(balanced(w,Z)){anchorHit++;return;}
  if(3*w<Z){wrongMajority++;return;}
 }
 double mean[MAXM][2]={},ma[3]={};
 const int N=picked.size();
 assert(N<MAXM);
 for(int o=0;o<L;o++){
  double la[4]={},g[4],pref[5]={};
  for(auto [k,x]:Q[o].terms){
   auto w=(long double)(x*moment[s][k]);
   int a=k%D,b=k/D%D,c=k/D/D,d=s-a-b-c;
   la[0]+=w*(a+1);la[1]+=w*(b+1);la[2]+=w*(c+1);la[3]+=w*(d+1);
  }
  for(int i=0;i<4;i++){g[i]=la[i]/((long double)W[o]*(s+4));pref[i+1]=pref[i]+g[i];}
  const double p=(long double)W[o]/(long double)Z;
  for(int a=0;a<3;a++)ma[a]+=p*pref[pos[o][a]+1];
  for(int i=0;i<N;i++){
   const auto&T=types[picked[i]];
   double norm=0,n[2]={};
   for(auto a:T.opts[o]){
    double w=a.coef*g[a.g[0]]*(T.size==2?g[a.g[1]]:1.0);norm+=w;
    for(int j=0;j<T.size;j++)n[j]+=w*(pref[a.g[j]]+g[a.g[j]]*(.5+slope(T.size,a,j)/6.0));
   }
   for(int j=0;j<T.size;j++)mean[i][j]+=p*n[j]/norm;
  }
 }
 vector<Cand> C;
 for(int x=0;x<N;x++)for(int i=0;i<types[picked[x]].size;i++){
  for(int a=0;a<3;a++)C.push_back({x,i,-1,a,abs(mean[x][i]-ma[a])});
  for(int y=x+1;y<N;y++)for(int j=0;j<types[picked[y]].size;j++)
   C.push_back({x,i,y,j,abs(mean[x][i]-mean[y][j])});
 }
 sort(C.begin(),C.end(),[](const Cand&x,const Cand&y){return x.d<y.d;});
 array<Term,MAXM> quo;
 Term SQ;for(int o=0;o<L;o++)SQ[o]=sorted(Q[o]);
 bool have[MAXM]={};
 for(auto [x,i,y,j,_]:C){
  probes++;
  const auto&A=types[picked[x]];
  if(!have[x]){for(int o=0;o<L;o++)quo[x][o]=divide(SQ[o],A.opts[o]);have[x]=true;}
  U count=0;
  if(y<0){
   for(int o=0;o<L;o++)for(auto a:A.opts[o])if(a.g[i]<=pos[o][j])
    count+=a.coef*eval(quo[x][o],s,a.shift);
   if(balanced(count,Z)){hit++;return;}
  }else{
   const auto&B=types[picked[y]];
   for(int o=0;o<L;o++){
    auto R=divide(quo[x][o],B.opts[o]);
    for(auto a:A.opts[o])for(auto b:B.opts[o]){
     int c=before6(A.size,a,i,B.size,b,j);
     if(c)count+=a.coef*b.coef*c*eval(R,s,a.shift+b.shift);
    }
   }
   if(balanced(count,6*Z)){hit++;return;}
  }
 }
 miss++;
 for(auto i:picked)residue<<i<<" ";
 residue<<"\n";
}
void scan(U left,int s,const Term&Q){
 while(left){
  int i=(uint64_t)left?__builtin_ctzll((uint64_t)left):64+__builtin_ctzll((uint64_t)(left>>64));left&=left-1;
  const auto&T=types[i];Term R;
  for(int o=0;o<L;o++)R[o]=multiply(Q[o],T.opts[o]);
  picked.push_back(i);total++;
  if(total%1000000==0)cerr<<"progress "<<total<<" residual "<<miss<<"\n";
  maxn=max(maxn,s+T.size+3);
  if(s+T.size>=12){high++;visit(R,s+T.size);}
  scan(left&T.adj,s+T.size,R);
  picked.pop_back();
 }
}
int main(int argc,char**argv){
 assert(argc>=2);
 string path=argv[1];ifstream in(path);residue.open(path+".remaining");
 uint64_t wantAll,wantHigh;int wantMax;
 in>>L>>m>>wantAll>>wantHigh>>wantMax;
 assert(m<128&&wantMax<28);
 for(int j=0;j<3;j++)in>>maj[j];
 for(int q=0;q<L;q++)for(int j=0;j<3;j++){int x;in>>x;pos[q][x]=j;}
 types.resize(m);
 for(int i=0;i<m;i++){
  auto&T=types[i];string w;in>>T.size>>w;T.adj=0;for(char c:w){assert('0'<=c&&c<='9');T.adj=T.adj*10+c-'0';}
  for(int o=0;o<L;o++){
   int l,r,x=0,y=0;in>>l>>r;if(T.size==2)in>>x>>y;
   for(int a=l;a<r;a++){
    if(T.size==1)T.opts[o].push_back({{a,0},unit[a],1});
    else for(int b=max(a,x);b<y;b++)T.opts[o].push_back({{a,b},unit[a]+unit[b],a==b?1:2});
   }
  }
 }
 U f[D]={1};for(int i=1;i<D;i++)f[i]=f[i-1]*i;
 for(int n=0;n<D;n++)for(int a=0;a<=n;a++)for(int b=0;a+b<=n;b++)for(int c=0;a+b+c<=n;c++)
  moment[n][a+D*b+D*D*c]=f[a]*f[b]*f[c]*f[n-a-b-c];
 Term I;for(int o=0;o<L;o++)I[o]=Poly{{{0,1}}};
 scan((U(1)<<m)-1,0,I);
 assert(total+1==wantAll&&high==wantHigh&&maxn==wantMax);
 cout<<"cases "<<total+1<<" high "<<high<<" anchors "<<anchorHit<<" wrong-majority "<<wrongMajority<<" other "<<hit<<" probes "<<probes<<" residual "<<miss<<" max "<<maxn<<endl;
}
