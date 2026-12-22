#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"

bool overlap5(F a,F b){for(int k=0;k<4;k++)if(a.b[k]&b.b[k])return true;return false;}
struct Raw{F f;C c;};
using Cap = array<uint8_t,32>;
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 if(P[3].size()!=58)return 3;
 vector<Part>known;
 for(auto p:P[3]){
  bool incl=false;
  eachPair(masks[p.c[1]],[&](int a,int b){incl|=a>=3;});
  if(!incl)continue;
  int seen=0;for(U q=p.f;q;q&=q-1)seen|=1<<(countr_zero(q)&3);
  if(seen!=15)abort();
  known.push_back(p);
 }
 if(known.size()!=9)return 4;
 vector<Raw> Q;unordered_map<F,int,Hash> ids;
 F ff;C c;ifstream min(argv[2]),cap(argv[3]);
 while(min>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){
  for(int j=0;j<16;j++){int x;if(!(cap>>x)||x<1||x>=18)return 5;c.a[j]=x;}
  ids.emplace(ff,Q.size());Q.push_back({ff,c});
 }
 if(Q.size()!=17595)return 6;
 vector<int> sym,first;
 for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][2]==2)sym.push_back(p);
 if(sym.size()!=6)return 7;
 vector<C>raised(Q.size());
 for(auto const&t:Q)for(int p:sym)raise(raised[ids.at(tr(t.f,pl[p]))],cp(t.c,p));
 for(int i=0;i<Q.size();i++){
  Q[i].c=raised[i];
  if(none_of(sym.begin(),sym.end(),[&](int p){return tr(Q[i].f,pl[p])<Q[i].f;}))first.push_back(i);
 }
 int phi[256],back[1024],trans[16][256];
 fill(begin(back),end(back),-1);static int pal[4]{0,3,1,2};
 for(int j=0;j<256;j++){
  int z=0;
  for(int m=0;m<4;m++){
   int b=(j>>m&1)+2*(j>>(4+m)&1);
   z|=pal[b]<<(2*(m+1));
  }
  phi[j]=z;back[z|2]=j;
 }
 for(int r=0;r<16;r++)for(int j=0;j<256;j++){
  int v=phi[j]^packed(7,r,true),x=v&3;
  trans[r][j]=x==2?back[v]:x==3?back[flip6(v)]:-1;
  if(x>=2&&trans[r][j]<0)abort();
 }
 int absent=idC(pt(0,1)),present=idC(pt(1,0));
 vector<Cap>E(Q.size());
 for(int i:first)for(int x=1;x<32;x++)
  E[i][x]=product[Q[i].c.a[x>>1]][x&1?present:absent];
 uint64_t total=0,colors=0,feasible=0;
 ofstream ghosts(argv[4]);
 for(auto p:known){
  vector<F>gmatch(Q.size());vector<Cap>G(Q.size());
  for(int i=0;i<Q.size();i++){
   each(Q[i].f,[&](int z){
    for(U s=p.f;s;s&=s-1){int a=trans[countr_zero(s)][z];if(a>=0)gmatch[i].set(a);}
   });
   for(int x=1;x<32;x++)G[i][x]=product[Q[i].c.a[x>>1]][p.c[x&7]];
  }
  uint64_t cand=0,surv=0,probes=0;
  for(int i:first)for(int j=0;j<Q.size();j++){
   ++probes;
   if(overlap5(Q[i].f,gmatch[j]))continue;++cand;
   bool ok0=true;
   for(int x=1;x<32;x++)if(!ok[E[i][x]][G[j][x]]){ok0=false;break;}
   if(!ok0)continue;
   if(++surv<=10000)ghosts<<hex<<p.f<<dec<<" "<<i<<" "<<j<<endl;
  }
  total+=probes;colors+=cand;feasible+=surv;
  cout<<"companion "<<hex<<p.f<<dec<<" E reps "<<first.size()<<" G "<<Q.size()<<" pairs "<<probes<<" disjoint "<<cand<<" all cuts "<<surv<<endl;
 }
 cout<<"same omission all-thin total "<<total<<" disjoint "<<colors<<" all cuts "<<feasible<<endl;
}
