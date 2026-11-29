#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using W=uint16_t;
using U=uint32_t;
W xs[16][65536],taus[65536];
unsigned annot[32];
int vv[5],phi[3];
W conv(W a,W b){
 if(popcount(a)+popcount(b)>16)return 65535;
 if(popcount(a)>popcount(b))swap(a,b);
 W c=0;
 for(;a&&c!=65535;a&=a-1)c|=xs[countr_zero(a)][b];
 return c;
}
int q(int p,int v){
 int P=annot[p],V=annot[v];
 int a=P>>3,b=V>>3;for(int i=0;i<3;i++)if(P>>i&1)b^=phi[i];
 return 4*a+b;
}
void init(){
 for(int i=0;i<32;i++){
  int p=0;
  for(int j=0;j<5;j++)if(i>>j&1)p^=vv[j];
  annot[p]=i;
 }
 for(int b=1;b<65536;b++)for(int x=0;x<16;x++)xs[x][b]=xs[x][b&(b-1)]|(1<<(x^countr_zero(unsigned(b))));
 for(int i=1;i<65536;i++){
  int z=countr_zero(unsigned(i));taus[i]=taus[i&(i-1)]|(1<<(z^(z>>2)));
 }
}
U fjoin(U x,U y){
 W a=x>>16,b=x,c=taus[b],d=y>>16,e=y,f=taus[e];
 W r=conv(b,f)|conv(c,e);
 W s=conv(a,f)|conv(c,d);
 return U(r)<<16|s;
}
int swapped[18], product[18][18], mergeC[18][18], ok[18][18];
vector<unsigned> masks{0};
unsigned pt(int u,int v){return 1u<<(5*u+v);}
void eachPair(unsigned x,auto fn){for(;x;x&=x-1){int i=countr_zero(x);fn(i/5,i%5);}}
unsigned canonC(unsigned x){
 unsigned d=x;
 eachPair(x,[&](int a,int b){eachPair(x,[&](int c,int e){
  if((c>a||e>b)&&c>=a&&e>=b)d&=~pt(a,b);
 });});return d;
}
int idC(unsigned h){auto i=find(masks.begin(),masks.end(),h);if(i==masks.end())abort();return i-masks.begin();}
void initC(){
 for(int u=0;u<=4;u++)for(int v=0;v<=4;v++)if(abs(v-u)<=1)masks.push_back(pt(u,v));
 for(int u=0;u<4;u++)masks.push_back(pt(u,u+1)|pt(u+1,u));
 if(masks.size()!=18)abort();
 for(int i=0;i<18;i++){
  unsigned s=0;eachPair(masks[i],[&](int a,int b){s|=pt(b,a);});swapped[i]=idC(s);
  for(int j=0;j<18;j++){
   mergeC[i][j]=idC(canonC(masks[i]|masks[j]));
   unsigned cand=0;
   eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){
    int x=a+c,y=b+d;
    cand|=pt(min({4,x,1+y}),min({4,y,1+x}));
    ok[i][j]|=x>=4&&y>=4;
   });});
   product[i][j]=idC(canonC(cand));
  }
 }
}

using Cuts=array<uint8_t,32>;
vector<U> pool;
unordered_map<U,int> id;
vector<Cuts> allCuts;
constexpr U full=0xffffffffu;
int score(U z){return popcount(z>>16)+2*popcount(z&65535);}
bool update(int i,Cuts const& c){
 bool yes=false;
 for(int j=0;j<32;j++){
  auto &x=allCuts[i][j];int v=mergeC[x][c[j]];
  if(v!=x){x=v;yes=true;}
 }
 return yes;
}
int leaf(int i){
 int e=i<5?1<<i:0;
 return (1u<<q(0,e))<<16|1u<<q(e,0);
}
int pop16(unsigned u){return popcount(u&65535U);}
bool thinCandidate(W f){
 int n=pop16(f);if(n<5||n>9)return false;
 for(int a=0;a<4;a++)if((f>>(4*a)&15)==15)return false;
 uint16_t linear=1;int b=countr_zero(f);
 for(int v=0;v<16;v++)if(f>>v&1)linear|=xs[b^v][linear];
 return linear==65535;
}
int main(int argc,char **argv){
 if(argc!=9)return 2;for(int i=0;i<5;i++)vv[i]=atoi(argv[1+i]);
 for(int j=0;j<3;j++)phi[j]=atoi(argv[6+j]);
 init();initC();
 size_t tries=0;
 for(int i=0;i<6;i++){
  U x=leaf(i);
  if(id.emplace(x,pool.size()).second)pool.push_back(x);
 }
 for(size_t i=0;i<pool.size();i++)for(int j=0;j<=i;j++){
  U z=fjoin(pool[i],pool[j]);tries++;
  if(z!=full&&id.emplace(z,pool.size()).second)pool.push_back(z);
 }
 cerr<<"projection color "<<pool.size()<<" joins "<<tries<<endl;
 sort(pool.begin(),pool.end(),[](U a,U b){int x=score(a),y=score(b);return x==y?a<b:x<y;});
 for(int i=0;i<pool.size();i++)id[pool[i]]=i;
 allCuts.resize(pool.size());
 for(int i=0;i<6;i++){
  Cuts c;
  for(int m=0;m<32;m++){
   int k=m>>i&1;
   c[m]=idC(pt(k,1-k));
  }
  update(id.at(leaf(i)),c);
 }
 size_t joins=0,trans=0;
 for(int l=0;l<pool.size();){
  int e=l+1;
  while(e<pool.size()&&score(pool[l])==score(pool[e]))e++;
  vector<array<int,3>> T;
  for(int i=l;i<e;i++)for(int j=0;j<=i;j++){
   U z=fjoin(pool[i],pool[j]);joins++;
   if(z!=full){T.push_back({i,j,id.at(z)});trans++;}
  }
  bool again;int rounds=0;
  do {
   again=false;rounds++;
   for(auto [i,j,k]:T){
    Cuts C;
    for(int m=0;m<32;m++)C[m]=product[allCuts[i][m]][allCuts[j][m]];
    if(update(k,C)&&k<e)again=true;
   }
  }while(again);
  cerr<<"score "<<score(pool[l])<<" count "<<e-l<<" transitions "<<T.size()<<" rounds "<<rounds<<endl;
  l=e;
 }
 vector<W> Kernel;
 for(unsigned g=1;g<32;g++)if(popcount(g)<=2)
  Kernel.push_back((1u<<q(0,0))|(1u<<q(g,0))|(1u<<q(0,g))|(1u<<q(g,g)));
 size_t sides=0,ds=0,possible=0,passed=0;
 for(int i=0;i<pool.size();i++){
  U X=pool[i];W A=X>>16,B=X;
  if(!thinCandidate(A))continue;
  sides++;
  for(int j=0;j<pool.size();j++){
   U Y=pool[j];W C=Y>>16,D=Y;
   if(A&C)continue;
   ds++;
   bool okCut=true;
   for(int m=1;m<32;m++)if(!ok[allCuts[i][m]][allCuts[j][m]]){okCut=false;break;}
   if(!okCut)continue;
   possible++;
   W F=conv(A,C);
   W Pal=F|conv(B,D)|conv(taus[B],taus[D]);
   bool okMerge=true;
   for(W K:Kernel)if(!(K&F)||conv(Pal,K)!=65535){okMerge=false;break;}
   if(!okMerge)continue;
   if(++passed<=10)cerr<<"remaining "<<hex<<X<<" "<<Y<<dec<<" sizes "<<pop16(A)<<" "<<pop16(C)<<endl;
  }
 }
 cout<<"CHECKED all projection states "<<pool.size()<<" joins "<<joins<<" transit "<<trans
     <<" high-rank candidate sides "<<sides<<" disjoint "<<ds<<" cutpossible "<<possible
     <<" passed all six-merge screens "<<passed<<endl;
}
