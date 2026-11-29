#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using C=array<uint8_t,16>;
constexpr U Full=~U(0);
int P[24][4],permMasks[24][16],permCol[24][64],pal[3][256],tau[64];
int seed(int a){
 return a|((1^(a&3)^(a>>2&3)^(a>>4&3))<<6);
}
void init(){
 array<int,4>b{0,1,2,3};int t=0;
 do {
  for(int i=0;i<4;i++)P[t][i]=b[i];
  for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)permMasks[t][m]|=1<<b[i];
  for(int a=0;a<64;a++){
   int x=seed(a),y=0;
   for(int i=0;i<4;i++)y|=(x>>(2*i)&3)<<(2*b[i]);
   permCol[t][a]=y&63;
  }
  t++;
 }while(next_permutation(b.begin(),b.end()));
 int ps[3][4]={{0,1,3,2},{0,2,1,3},{0,3,2,1}};
 for(int a=0;a<256;a++)for(int p=0;p<3;p++)
  for(int i=0;i<4;i++)pal[p][a]|=ps[p][a>>(2*i)&3]<<(2*i);
 for(int a=0;a<64;a++)tau[a]=pal[0][seed(a)]&63;
}
U perm(U x,int p){
 U z=0;
 for(;x;x&=x-1)z|=U(1)<<permCol[p][countr_zero(x)];
 return z;
}
C perm(C a,int p){
 C b{};
 for(int i=0;i<16;i++)b[permMasks[p][i]]=a[i];
 return b;
}
bool pure(U f){
 if(popcount(f)%4)return false;
 for(int a=0;a<4;a++)for(int b=0;b<a;b++){
  int g=(1<<(2*b)) | (a<3?(1<<(2*a)):0);
  bool st=true;
  for(U r=f;r;r&=r-1){
   int z=countr_zero(r);
   if(!(f>>(z^g)&1)||!(f>>(z^(g*2))&1)){st=false;break;}
  }
  if(st)return true;
 }
 return false;
}
struct S{
 U f;C cuts;
 array<uint16_t,16> R;
 array<U,16> T;
};
vector<S> table;
void read(char const* name){
 ifstream f(name);map<U,C> M;
 U x;string cs;int n=0;
 while(f>>hex>>x>>cs){
  n++;
  if(cs.size()!=16)abort();C c;
  for(int j=0;j<16;j++)c[j]=cs[j]-'0';
  bool active=true;for(int i=0;i<4;i++)active&=c[1<<i]!=0;
  if(!active||pure(x))continue;
  for(int p=0;p<24;p++){
   auto y=perm(x,p);auto d=perm(c,p);auto &e=M[y];
   for(int i=0;i<16;i++)e[i]=max(e[i],d[i]);
  }
 }
 if(n!=2871)abort();
 for(auto [x,c]:M){
  S s{x,c,{},{}};
  for(U f=x;f;f&=f-1){
   int a=seed(countr_zero(f)),b=pal[1][a],d=pal[2][a];
   s.R[b&15]|=1u<<(b>>4);
   s.T[d&15]|=U(1)<<(16*(d>>4&3));
  }
  table.push_back(s);
 }
}
int rootCut(C const&a,C const&b,int h,int m){
 int x=h+((m&3)<<2),y=h+(m&12);
 return min({4,a[x]+b[y],1+a[15^x]+b[15^y]});
}
U paired(S const&a,S const&b){
 U z=0;
 for(int x=0;x<16;x++)
  for(unsigned r=a.R[x];r;r&=r-1)z|=b.T[x]<<countr_zero(r);
 U w=z;for(;z;z&=z-1)w|=U(1)<<tau[countr_zero(z)];
 return w;
}
bool dominates(C const&a,C const&b){
 for(int m=1;m<15;m++)if(a[m]<b[m])return false;
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;init();read(argv[1]);
 cerr<<"rooted labelled four-support nonfull noK profiles "<<table.size()<<endl;
 unordered_map<U,C> atoms;
 size_t checks=0,cutp=0,empty=0,full=0,pure4=0;
 for(int i=0;i<table.size();i++){
  auto const&A=table[i];
  for(int j=0;j<=i;j++){
   auto const&B=table[j];checks++;
   if(rootCut(A.cuts,B.cuts,1,0)<4||rootCut(A.cuts,B.cuts,2,0)<4||rootCut(A.cuts,B.cuts,3,0)<4)continue;
   cutp++;
   auto Z=paired(A,B);
   if(!Z){empty++;continue;}
   if(Z==Full){full++;continue;}
   if(pure(Z)){pure4++;continue;}
   C d{};
   for(int m=0;m<16;m++){
    int x=4;
    for(int h=0;h<4;h++)x=min(x,rootCut(A.cuts,B.cuts,h,m));
    d[m]=x;
   }
   auto &c=atoms[Z];for(int m=0;m<16;m++)c[m]=max(c[m],d[m]);
  }
  if(i%1000==0)cerr<<"left "<<i<<" pairs "<<checks<<" pair-cutpossible "<<cutp<<" atoms "<<atoms.size()<<endl;
 }
 cerr<<"pair composition checked "<<checks<<" hidden-cutpossible "<<cutp<<" empty "<<empty<<" full "<<full<<" pure "<<pure4<<" atoms "<<atoms.size()<<endl;
 ofstream out(argv[2]);
 size_t disj=0,ghosts=0;
 for(auto [z,c]:atoms)for(auto const&s:table){
  if(z&s.f)continue;
  disj++;bool ok=true;
  for(int m=1;m<15;m++)if(c[m]+s.cuts[m]<4){ok=false;break;}
  if(!ok)continue;
  if(++ghosts<=8)cerr<<"cutpos disjoint sizes "<<popcount(z)<<" "<<popcount(s.f)<<endl;
  out<<hex<<z<<" "<<s.f<<dec<<" ";for(auto u:c)out<<int(u);out<<" ";for(auto u:s.cuts)out<<int(u);out<<"\n";
 }
 cerr<<"FINISHED balanced Helly "<<table.size()<<" paired atoms "<<atoms.size()<<" disjoint "<<disj<<" cutpossible "<<ghosts<<endl;
}
