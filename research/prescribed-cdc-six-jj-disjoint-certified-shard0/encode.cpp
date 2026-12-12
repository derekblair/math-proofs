#include "helpers.cpp"
#include <functional>
#include <sstream>
int map0(int omit,int q){int r=0,j=0;for(int i=0;i<6;i++)if(i!=omit){r|=(q>>i&1)<<j;++j;}return r;}
struct CNF{
 ofstream file;uint64_t clauses=0;int vars=0;
 CNF(char const*p):file(p){file<<string(63,' ')<<"\n";}
 int fresh(){return ++vars;}
 void add(initializer_list<int> a){for(int x:a)file<<x<<" ";file<<"0\n";++clauses;}
 void add(vector<int>const&a){for(int x:a)file<<x<<" ";file<<"0\n";++clauses;}
 void done(){file.seekp(0);file<<"p cnf "<<vars<<" "<<clauses;file.flush();}
};
bool hasLineC(F f,int d,int s){
 int v=countr_zero(unsigned(s)),w[16]{},n=1;
 for(int j=v+1;j<5;j++)if(s>>j&1){
  int q=(v<4?1<<v:0)^(j<4?1<<j:0);
  int h=((d&1)?q:0)|((d&2)?q<<4:0);
  for(int k=0;k<n;k++)w[n+k]=w[k]^h;n*=2;
 }
 bool hit=false;each(f,[&](int x){if(hit)return;for(int k=1;k<n;k++)if(!f.has(x^w[k]))return;hit=true;});
 return hit;
}
int globalMask(int m,int om){int n=(1<<om)-1;return (m&n)|((m&~n)<<1);}
int main(int argc,char**argv){
 if(argc!=7)return 2;init();initC();initJ();
 int maskMode=atoi(argv[5]);if(maskMode<0||maskMode>2)return 2;
 vector<F>P;vector<C> caps;F f;C c;
 ifstream p(argv[1]),q(argv[2]);while(p>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int n;if(!(q>>n)||n<1||n>=18)return 3;c.a[i]=n;}
  P.push_back(f);caps.push_back(c);
 }
 if(P.size()!=17595)return 4;
 vector<array<uint32_t,2>> lines;
 for(auto f:P){
  array<uint32_t,2>z{};
  for(int d=0;d<2;d++)for(int s=0;s<32;s++)if(popcount(unsigned(s))>=2&&hasLineC(f,d+1,s))z[d]|=1u<<s;
  lines.push_back(z);
 }
 array<vector<int>,4> forced;
 ifstream fd(argv[6]);string r;
 for(int i=0;i<4;i++){
  if(!getline(fd,r))return 4;
  int k;istringstream row(r);
  while(row>>k){if(k<0||k>=P.size())return 5;forced[i].push_back(k);}
  if(forced[i].empty())return 6;
 }
 CNF Cnf(argv[3]);ofstream selectors(argv[4]);
 int X[4][256],Y[2][1024],Line[4][2][32]{},G[4][32][18]{},End[2][32][18]{};
 for(int i=0;i<4;i++)for(auto &x:X[i])x=Cnf.fresh();
 for(int e=0;e<2;e++)for(auto &x:Y[e])x=Cnf.fresh();
 for(int i:{0,1,2,3})for(int d=0;d<2;d++)for(int s=0;s<32;s++)if(popcount(unsigned(s))>=2)Line[i][d][s]=Cnf.fresh();
 vector<int>M;
 for(int m=1;m<32;m++)if(maskMode==2||(maskMode==1&&popcount(unsigned(m))==1))M.push_back(m);
 for(int i=0;i<4;i++)for(int m:M)for(int j=1;j<18;j++)G[i][m][j]=Cnf.fresh();
 for(int i=0;i<2;i++)for(int m:M)for(int j=1;j<18;j++)End[i][m][j]=Cnf.fresh();
 int sym=-1;for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][2]==2&&pm[p][4]==4&&pm[p][8]==16)sym=p;
 if(sym<0)abort();
 for(int i=0;i<4;i++){
  int remap[32];for(int m:M)remap[m]=map0(i,m);
  vector<int> choice;
  for(int k:forced[i])choice.push_back(k);
  array<uint8_t,32> ncap{};
  const int trunk=Cnf.fresh();Cnf.add({trunk});
  function<void(vector<int> const&,int,F,F,array<uint32_t,2>,array<uint8_t,32>)> node;
  node=[&](auto const&dom,int v,F pos,F neg,array<uint32_t,2> flags,array<uint8_t,32> cp){
   F yes=full,possible{};
   array<uint32_t,2> l{~0u,~0u};
   uint8_t c[32]{};for(int m:M)c[m]=get(caps[dom[0]],remap[m]);
   int cnt[256]{};
   for(int k:dom){
    F a=P[k];
    for(int j=0;j<4;j++)yes.b[j]&=a.b[j],possible.b[j]|=a.b[j];
    each(a,[&](int z){++cnt[z];});
    l[0]&=lines[k][0];l[1]&=lines[k][1];
    for(int m:M)if(c[m]&&c[m]!=get(caps[k],remap[m]))c[m]=0;
   }
   F no{};for(int j=0;j<4;j++)no.b[j]=~possible.b[j];
   each(yes,[&](int z){if(!pos.has(z))Cnf.add({-v,X[i][z]});});
   each(no,[&](int z){if(!neg.has(z))Cnf.add({-v,-X[i][z]});});
   if(true)
    for(int d=0;d<2;d++)for(unsigned s=l[d]&~flags[d];s;s&=s-1)Cnf.add({-v,Line[i][d][countr_zero(s)]});
   auto nc=cp;
   for(int m:M)if(c[m]&&!cp[m])Cnf.add({-v,G[i][m][c[m]]}),nc[m]=c[m];
   if(dom.size()==1){selectors<<v<<" "<<i<<" "<<dom[0]<<"\n";return;}
   int k=-1,gap=0;
   for(int j=0;j<256;j++){
    int w=min(cnt[j],int(dom.size())-cnt[j]);
    if(w>gap){gap=w;k=j;}
   }
   if(k<0)abort();vector<int>A,B;
   for(int j:dom)(P[j].has(k)?A:B).push_back(j);
   int a=Cnf.fresh(),b=Cnf.fresh();
   Cnf.add({-v,a,b});Cnf.add({-a,v});Cnf.add({-b,v});Cnf.add({-a,-b});
   node(A,a,yes,no,l,nc);node(B,b,yes,no,l,nc);
  };
  node(choice,trunk,F{},F{},array<uint32_t,2>{},ncap);
 }
 for(int i:{2,3})for(int d=0;d<2;d++)for(int a=0;a<32;a++)for(int b=0;b<32;b++){
  if(!Line[0][d][a]||!Line[i][d][b])continue;
  int u=globalMask(a,0),v=globalMask(b,i);
  if((u|v)==63&&(u&v))Cnf.add({-Line[0][d][a],-Line[i][d][b]});
 }
 struct LineChoice {int v;int rank;array<uint16_t,3> N,S;};
 vector<LineChoice> choices[4];
 int Lp[4]{0,2,1,3},Rp[4]{0,3,1,2},Tp[4]{0,1,3,2};
 for(int i=0;i<4;i++)for(int d=1;d<=3;d++)for(int s=2;s<32;s++){
  if(popcount(unsigned(s))<2||popcount(unsigned(s))>4)continue;
  int v=Line[i][d==1?0:1][s],u=globalMask(s,i),r=countr_zero(unsigned(u));
  int c=(i&1)?Rp[d]:Lp[d],b=i>=2?Tp[c]:c;
  LineChoice x{v,0,{},{}};
  for(int j=r+1;j<6;j++)if(u>>j&1){
   int e=(r<5?1<<(2*r):0)^(j<5?1<<(2*j):0);
   x.N[x.rank]=e*c;x.S[x.rank++]=e*b;
  }
  choices[i].push_back(x);
 }
 set<array<int,4>> learnt;
 auto ful=[&](LineChoice a,LineChoice b,LineChoice c,LineChoice d,bool t){
  uint16_t basis[10]{};int rank=0;
  auto plus=[&](array<uint16_t,3> w,int size){
   for(int j=0;j<size;j++){
    uint16_t z=w[j];
    while(z){
     int k=bit_width(z)-1;
     if(!basis[k]){basis[k]=z;++rank;break;}
     z^=basis[k];
    }
   }
  };
  plus(a.N,a.rank);plus(b.N,b.rank);plus(t?c.S:c.N,c.rank);plus(t?d.S:d.N,d.rank);
  return rank==10;
 };
 for(auto a:choices[0])for(auto b:choices[1])for(auto c:choices[2])for(auto d:choices[3]){
  if(a.rank+b.rank+c.rank+d.rank<10)continue;
  array<int,4> key{a.v,b.v,c.v,d.v};
  if(learnt.contains(key))continue;
  if(ful(a,b,c,d,false)||ful(a,b,c,d,true))learnt.insert(key);
 }
 for(auto c:learnt)Cnf.add({-c[0],-c[1],-c[2],-c[3]});
 cerr<<"safe affine rank propagation clauses "<<learnt.size()<<endl;
 for(int e=0;e<2;e++)for(int a=0;a<256;a++)for(int b=0;b<256;b++){
  int i=2*e,j=i+1,z=colJ[i][0][a]^colJ[j][1][b];
  Cnf.add({-X[i][a],-X[j][b],Y[e][z]});
  if(tauJ[z]!=z)Cnf.add({-X[i][a],-X[j][b],Y[e][tauJ[z]]});
 }
 for(int z=0;z<1024;z++)Cnf.add({-Y[0][z],-Y[1][z]});
 int ok2[18][18]{};
 for(int i=1;i<18;i++)for(int j=1;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){ok2[i][j]|=a+c>=4&&b+d>=4;});});
 for(int m:M)for(int i=1;i<18;i++)for(int j=1;j<18;j++){
  if(!ok2[i][j])Cnf.add({-End[0][m][i],-End[1][m][j]});
  for(int e=0;e<2;e++)Cnf.add({-G[2*e][m][i],-G[2*e+1][m][j],End[e][m][product[i][j]]});
 }
 Cnf.done();
 cout<<"temporary exact finite CNF vars "<<Cnf.vars<<" clauses "<<Cnf.clauses<<" cut masks "<<M.size()<<endl;
}
