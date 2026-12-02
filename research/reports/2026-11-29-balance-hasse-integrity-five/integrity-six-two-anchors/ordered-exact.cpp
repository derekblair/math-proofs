#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using U=__uint128_t;
constexpr int D=33;
struct Term{int a,b; U c;};
using Poly=vector<Term>;
struct Type{vector<int>d;Poly p;};
vector<Type> V;
U C[35][35],scratch[D][D];
unordered_map<uint64_t,Poly> events;
struct Candidate{int x,y,i,j;double dist;};
Poly fibres(const vector<int>&D0){
 int n=D0.size(),N=1<<n,O=N-4;
 int req[1024]={},le[1024]={1};bool ideal[1024]={true};
 for(int x=1;x<N;x++){
  int b=x&-x;req[x]=req[x-b]|D0[__builtin_ctz(b)];ideal[x]=!(req[x]&~x);
  for(int z=x;z;z&=z-1){
   int v=__builtin_ctz(z);if(!(D0[v]&x))le[x]+=le[x^(1<<v)];
  }
 }
 Poly p;int r[9][9]={};
 for(int X=O;;X=(X-1)&O){
  if(ideal[X]&&!(D0[0]&~X)){
   int left=O^X,A=X|1;
   for(int Y=left;;Y=(Y-1)&left){
    int Z=A|Y;
    if(ideal[Z]&&!(D0[1]&~Z)){
     int a=__builtin_popcount(X),b=__builtin_popcount(Y);
     r[a][b]+=le[X]*le[Y]*le[left^Y];
    }
    if(!Y)break;
   }
  }
  if(!X)break;
 }
 for(int a=0;a+2<=n;a++)for(int b=0;a+b+2<=n;b++)if(r[a][b])p.push_back({a,b,(U)r[a][b]});
 return p;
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
const Poly& event(int a,int b,int x,int y){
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
int main(int argc,char**argv){
 int cap=argc>1?atoi(argv[1]):100000,mode=argc>2?atoi(argv[2]):1;
 assert(mode==1);
 string root="";
 ifstream in(root+"edgebase1.txt"),r(root+"resid-1.txt");
 int L,K;in>>L>>K;V.resize(L);
 for(auto&T:V){int s;in>>s;T.d.resize(s);for(int&i:T.d)in>>i;T.p=fibres(T.d);}
 for(int n=0;n<35;n++){C[n][0]=C[n][n]=1;for(int i=1;i<n;i++)C[n][i]=C[n-1][i-1]+C[n-1][i];}
 vector<int> last={};vector<Poly> keep={{{0,0,1}}};vector<int> sizes={0};
 int count=0,no=0,probe=0,maxprobe=0;
 string row;
 while(count<cap&&getline(r,row)){
  istringstream parse(row);vector<int> F;int k;while(parse>>k)F.push_back(k);
  assert(!F.empty());
  int n=F.size(),common=0;
  while(common<(int)last.size()&&common<n&&F[common]==last[common])common++;
  keep.resize(common+1);sizes.resize(common+1);
  for(int i=common;i<n;i++){const auto&t=V[F[i]];int s=t.d.size()-2;keep.push_back(mul(keep.back(),sizes.back(),t.p,s));sizes.push_back(sizes.back()+s);}
  last=F;int S=sizes.back();
  U Z=0;long double g[3]={};
  for(auto t:keep.back()){
   Z+=t.c;g[0]+=(long double)t.c*(t.a+1);g[1]+=(long double)t.c*(t.b+1);g[2]+=(long double)t.c*(S-t.a-t.b+1);
  }
  assert(Z!=0);
  double pos[4]={};for(int j=0;j<3;j++)pos[j+1]=pos[j]+g[j]/((long double)Z*(S+3));
  vector<Candidate> Q;
  double mean[10][6]={};
  for(int i=0;i<n;i++){
   const auto&t=V[F[i]];
   for(int x=2;x<(int)t.d.size();x++){
    int lo=0,hi=3,anc=__builtin_popcount(t.d[x]&~3),desc=0;
    for(int y=0;y<(int)t.d.size();y++)if(t.d[y]>>x&1)desc+=y>=2;
    for(int a=0;a<2;a++){if(t.d[x]>>a&1)lo=max(lo,a+1);if(t.d[a]>>x&1)hi=min(hi,a+1);}
    mean[i][x]=pos[lo]+(pos[hi]-pos[lo])*(1.0+anc)/(2.0+anc+desc);
   }
  }
  for(int i=0;i<n;i++){
   const auto&t=V[F[i]];
   for(int x=0;x<(int)t.d.size();x++)for(int y=max(2,x+1);y<(int)t.d.size();y++)
    if(!(t.d[y]>>x&1)&&!(t.d[x]>>y&1)){
     double a=x<2?pos[x+1]:mean[i][x];
     Q.push_back({x,y,i,i,abs(a-mean[i][y])});
    }
   for(int j=i+1;j<n;j++)for(int x=2;x<(int)t.d.size();x++)for(int y=2;y<(int)V[F[j]].d.size();y++)
    Q.push_back({x,y,i,j,abs(mean[i][x]-mean[j][y])});
  }
  sort(Q.begin(),Q.end(),[](auto a,auto b){return a.dist<b.dist;});
  bool ok=false;int probes=0;
  map<pair<int,int>,pair<Poly,int>> cache;
  for(auto [x,y,i,j,_]:Q){
   probes++;probe++;
   auto key=pair{i,j};auto p=cache.find(key);
   if(p==cache.end()){
    Poly R={{0,0,1}};int s=0;
    for(int k=0;k<n;k++)if(k!=i&&k!=j){
     auto&T=V[F[k]];int r=T.d.size()-2;R=mul(R,s,T.p,r);s+=r;
    }
    p=cache.emplace(key,make_pair(move(R),s)).first;
   }
   const auto&[R,w]=p->second;
   U B=eval(R,w,event(F[i],F[j],x,y),S-w);
   if(balanced(B,Z)){ok=true;break;}
  }
  maxprobe=max(maxprobe,probes);
  count++;
  if(!ok){no++; cout<<"unresolved "<<row<<endl;break;}
  if(count%10000==0)cout<<"progress "<<count<<" probes "<<probe<<" cache "<<events.size()<<endl;
 }
 cout<<"checked "<<count<<" miss "<<no<<" probes "<<probe<<" maxprobe "<<maxprobe<<" cache "<<events.size()<<endl;
}
