#define ONE_CROSS_LIB
#include "helpers.cpp"
#include <sstream>
int sig[4]{0,3,2,1},sigma64[64];
U mask1[3],mask3[3];
U twist(U a,int d){
 if(d&1)a=((a&0x5555555555555555ull)<<1)|((a>>1)&0x5555555555555555ull);
 if(d&2)a=((a&0x3333333333333333ull)<<2)|((a>>2)&0x3333333333333333ull);
 if(d&4)a=((a&0x0f0f0f0f0f0f0f0full)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0full);
 if(d&8)a=((a&0x00ff00ff00ff00ffull)<<8)|((a>>8)&0x00ff00ff00ff00ffull);
 if(d&16)a=((a&0x0000ffff0000ffffull)<<16)|((a>>16)&0x0000ffff0000ffffull);
 if(d&32)a=(a<<32)|(a>>32);return a;
}
U xorSum(U a,U b){
 if(!a||!b)return 0;
 if(popcount(a)+popcount(b)>64)return ~0ull;
 if(popcount(a)>popcount(b))swap(a,b);
 U r=0;for(;a;a&=a-1){r|=twist(b,countr_zero(a));if(r==~0ull)break;}
 return r;
}
U sigmaWord(U a){
 for(int k=0;k<3;k++){
  int shift=2<<(2*k);U u=mask1[k],v=mask3[k];
  a=(a&~(u|v))|((a&u)<<shift)|((a&v)>>shift);
 }
 return a;
}
int val(int b,int m){return 2*(b>>(4+m)&1)+(b>>m&1);}
struct EndpointAtom{array<U,4> r,s;};
EndpointAtom atom(F f){
 EndpointAtom z{};
 each(f,[&](int b){
  int x=val(b,2),w=val(b,0)|(val(b,1)<<2)|(val(b,3)<<4);
  z.r[x]|=1ull<<w;z.s[sig[x]]|=1ull<<sigma64[w];
 });
 return z;
}
uint16_t take1(U a,int c){
 a>>=4*c;
 return (a&15)|((a>>12)&240)|((a>>24)&3840)|((a>>36)&61440);
}
void compute(EndpointAtom const&C,EndpointAtom const&D,F*q){
 U a[16];for(int x=0;x<4;x++)for(int y=0;y<4;y++)a[x+4*y]=xorSum(C.r[y],D.s[x]);
 for(int x=0;x<4;x++)for(int y=0;y<4;y++){
  U z=a[x+4*y]|sigmaWord(a[sig[x]+4*sig[y]]);
  int slot=x+4*y;for(int k=0;k<4;k++)q[k].b[slot>>2]|=U(take1(z,k))<<((slot&3)*16);
 }
}
bool sub(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
int codeBPrime(int b){return sig[val(b,0)]|sig[val(b,3)]<<2|sig[val(b,1)]<<4|sig[val(b,2)]<<6;}
F invert_for_B(F f){F out;for(int b=0;b<256;b++)if(f.has(codeBPrime(b)))out.set(b);return out;}
int old(int absolute,int omitted){return absolute-(absolute>omitted);}
int oldToPhysical(int k,int omitted){return k+(k>=omitted);}
int idx(array<int,5> p){
 for(int r=0;r<120;r++){
  bool same=true;for(int j=0;j<5;j++)same&= pm[r][1<<j]==1<<p[j];
  if(same)return r;
 }
 abort();
}
using Lists=vector<vector<int>>;
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initJ();
 vector<F> X;F f;ifstream in(argv[1]);unordered_map<F,int,Hash> ids;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){ids.emplace(f,X.size());X.push_back(f);}
 if(X.size()!=17595)return 3;
 const int N=X.size();Lists all(N),hard(N);
 vector<array<int,24>> orbit(N);
 vector<int> q;for(int r=0;r<120;r++)if(pm[r][1]==1)q.push_back(r);
 if(q.size()!=24)return 4;
 for(int k=0;k<N;k++)for(int r=0;r<24;r++)orbit[k][r]=ids.at(tr(X[k],pl[q[r]]));
 ifstream row(argv[2]);int x,y,h;uint64_t n=0;
 while(row>>x>>y>>h){
  if(x<0||x>=N||y<0||y>=N)return 5;++n;
  for(int r=0;r<24;r++){
   int a=orbit[x][r],b=orbit[y][r];all[a].push_back(b);
   if(h)hard[a].push_back(b);
  }
 }
 if(n!=753039)return 6;
 auto clean=[](Lists& A){uint64_t n=0;for(auto &v:A){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());n+=v.size();}return n;};
 cerr<<"literal bad edges "<<clean(all)<<" bad+affine-isolation "<<clean(hard)<<endl;
 auto place=[&](int a,int b,Lists const& in,bool transpose){
  array<int,6>p; p[0]=a;p[1]=b;
  int t=2;for(int j=0;j<6;j++)if(j!=a&&j!=b)p[t++]=j;
  array<int,5>u,v;for(int i=0;i<5;i++){
   u[i]=old(p[oldToPhysical(i,0)],a);v[i]=old(p[oldToPhysical(i,1)],b);
  }
  int l=idx(u),r=idx(v);vector<int>L(N),R(N);
  for(int i=0;i<N;i++){L[i]=ids.at(tr(X[i],pl[l]));R[i]=ids.at(tr(X[i],pl[r]));}
  Lists out(N);
  for(int i=0;i<N;i++)for(int j:in[i]){
   if(!transpose)out[L[i]].push_back(R[j]);else out[R[j]].push_back(L[i]);
  }
  return out;
 };
 Lists c=place(0,2,hard,false),d=place(0,3,hard,false),B=place(1,2,all,true),D=place(1,3,all,true);

 for(int z=0;z<64;z++)for(int j=0;j<3;j++){
  int a=z>>(2*j)&3; sigma64[z]|=sig[a]<<(2*j);
  if(a==1)mask1[j]|=1ull<<z;if(a==3)mask3[j]|=1ull<<z;
 }
 F support[5][4];
 for(int z=0;z<256;z++)for(int k=0;k<5;k++){
  int x=k<4?val(z,k):2*(popcount(unsigned(z>>4))&1)+1-(popcount(unsigned(z&15))&1);
  support[k][x].set(z);
 }
 auto hit=[&](F x,F y){for(int j=0;j<4;j++)if(x.b[j]&y.b[j])return true;return false;};
 vector<EndpointAtom>S;for(F f:X){
  if(f.size()<16||tr(f,tau)!=f)return 7;
  for(int j=0;j<5;j++)for(int c:{2,3})if(!hit(f,support[j][c]))return 7;
  S.push_back(atom(f));
 }
 int symmetry[3]{idx({0,2,1,3,4}),idx({0,1,2,4,3}),idx({0,2,1,4,3})};
 uint64_t raw=0,fully=0,dense=0,controls=0,rows=0,zero=0,bycard=0,bysupport=0,bydomain=0;
 for(int a=0;a<N;a++){
  if(X[a].size()<48)continue;
  bool min=true;for(int p:symmetry)if(tr(X[a],pl[p])<X[a]){min=false;break;}
  if(!min)continue;
  ++rows;
  if(c[a].empty()||d[a].empty()){++zero;continue;}
  vector<pair<int,int>> A;
  each(X[a],[&](int z){A.push_back({val(z,0),(val(z,3)<<2)|(val(z,1)<<4)|(val(z,2)<<6)});});
  bool first=true;
  for(int j:c[a])for(int k:d[a]){
   F q[4];compute(S[j],S[k],q);F good{};
   for(auto [t,delta]:A){
    auto const&f=q[t];for(int i=0;i<4;i++)good.b[i^(delta>>6)]|=twist(f.b[i],delta&63);
    if(good==full)break;
   }
   // Independent direct 1024-word palette formula for every nonfull pair
   // and for the first pair in every nonempty isolated-A row.
   if(first||good!=full){
    auto exact=invert_for_B(good);
    auto Right=compileJ(2,3,X[j],X[k]);
    for(int b=0;b<256;b++){
     bool yes=false;each(X[a],[&](int z){int u=colJ[0][0][z]^colJ[1][1][b];yes|=(Right[u>>6]>>(u&63)&1)!=0;});
     if(yes!=exact.has(b))return 8;
    }
    first=false;controls+=256;
   }
   ++raw;
   if(good==full)++fully;
   else if(good.size()>240)++dense;
   else {
    auto lit=invert_for_B(good);lit.add(tr(lit,tau));F bad;
    for(int u=0;u<4;u++)bad.b[u]=~lit.b[u];
    if(bad.size()<16){++bycard;continue;}
    bool possible=true;
    for(int i=0;i<5&&possible;i++)possible&=hit(support[i][2],bad)&&hit(support[i][3],bad);
    if(!possible){++bysupport;continue;}
    auto fit=[&](int b){return sub(X[b],bad)&&find(D[k].begin(),D[k].end(),b)!=D[k].end();};
    if(any_of(B[j].begin(),B[j].end(),fit)){
     cout<<"inverse unresolved "<<a<<" "<<j<<" "<<k<<" good "<<good.size()<<endl;return 9;
    }
    ++bydomain;
   }
  }
 }
 cout<<"cardinality >= 48, reps "<<rows<<", empty "<<zero<<", exact ACD "<<raw
     <<", full "<<fully<<", >240 "<<dense<<", strict "<<bycard+bysupport+bydomain<<", unresolved 0"<<endl;
 cerr<<"deep independent counters: tau/card "<<bycard<<", support "<<bysupport
     <<", actual domain "<<bydomain<<", physical controls "<<controls<<endl;
}
