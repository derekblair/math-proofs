#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr array<int,9>P{1,3,9,27,81,243,729,2187,6561};
using Role=array<int,8>;
using Edge=pair<int,int>;
using Word=uint16_t;
vector<Edge> graph;
vector<Role> aut;
array<bool,6561> rank_good{};
vector<Role> reps;
array<array<int,6>,729> digits{};
ofstream detail;
struct Core{int rare,flags;vector<Word> words;};
vector<Core> allCore;
array<Core,64> noRare;
array<int,3>A{};

void init(int mode){
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)
  if(Edge{a,b}!=Edge{0,1}&&Edge{a,b}!=(mode?Edge{0,2}:Edge{2,3}))graph.emplace_back(a,b);
 assert(graph.size()==8);
 array<int,5> m{0,1,2,3,4};
 do{
  Role act{};bool ok=true;
  for(int a=0;a<8;a++){
   auto[u,v]=graph[a];Edge target=minmax(m[u],m[v]);
   int k=find(graph.begin(),graph.end(),target)-graph.begin();
   if(k==8){ok=false;break;}
   act[a]=k;
  }
  if(ok)aut.push_back(act);
 }while(next_permutation(m.begin(),m.end()));
 if(!mode)assert(aut.size()==8);
 Role x{0,1,2,3,4,5,6,7};
 do{
  if(x[4]>x[5]||x[6]>x[7])continue;
  bool m=true;
  for(auto&a:aut){
   Role y;
   for(int j=0;j<8;j++)y[j]=a[x[j]];
   if(y[4]>y[5])swap(y[4],y[5]);
   if(y[6]>y[7])swap(y[6],y[7]);
   if(y<x){m=false;break;}
  }
  if(m)reps.push_back(x);
 }while(next_permutation(x.begin(),x.end()));
 if(mode)assert(reps.size()>=2520);
 for(int w=0;w<729;w++){int z=w;for(int&v:digits[w])v=z%3,z/=3;}
 for(int k=0;k<6561;k++){
  int x=k,r=0;array<int,8>B{};
#ifdef AUDIT
  array<bool,256>S{};S[0]=true;
#endif
  for(auto[a,b]:graph){
   int h=x%3+1;x/=3;
   int v=((h<<(2*a))^(h<<(2*b)))&255;
#ifndef AUDIT
   while(v){int j=bit_width(unsigned(v))-1;if(B[j])v^=B[j];else{B[j]=v;r++;break;}}
#else
   auto Q=S;for(int j=0;j<256;j++)if(Q[j])S[j^v]=true;
#endif
  }
#ifdef AUDIT
  r=all_of(S.begin(),S.end(),[](bool b){return b;})?8:0;
#endif
  rank_good[k]=(r==8);
 }
}

using RR=pair<int,int>; // (observed base-three word contribution, rare XOR)
vector<RR> arm(int j,int r,int f,int firstIndex,int firstPlain){
 vector<RR> W;
#ifndef AUDIT
 auto rec=[&](auto const&self,int i,int c,int z,int rare)->void{
  if(j==2&&i==A[j]){W.emplace_back(z,rare);return;}
  int e=firstIndex+i;
  for(int d=0;d<3;d++)if((d!=c)==bool(f>>e&1)){
   int load=(r>>e&1)?((d+1)^(c+1)):0;
   if(i==A[j])W.emplace_back(z+d*P[4+j],rare^load);
   else for(int u=0;u<3;u++)if(u!=d)
    self(self,i+1,3-u-d,z+u*P[firstPlain+i],rare^load);
  }
 };
 rec(rec,0,j,0,0);
#else
 array<array<vector<int>,4>,3>B;
 B[j][0].push_back(0);
 for(int i=0;i<A[j]+(j<2?1:0);i++){
  array<array<vector<int>,4>,3>C;
  int e=firstIndex+i;
  for(int a=0;a<3;a++)for(int b=0;b<3;b++)if((a!=b)==bool(f>>e&1)){
   int step=(r>>e&1)?((a+1)^(b+1)):0;
   for(int q=0;q<4;q++)for(int w:B[a][q])
    if(i==A[j])W.emplace_back(w+b*P[4+j],q^step);
    else for(int p=0;p<3;p++)if(p!=b)C[3-p-b][q^step].push_back(w+p*P[firstPlain+i]);
  }
  B=move(C);
 }
 if(j==2)for(auto&H:B)for(int z=0;z<4;z++)for(int w:H[z])W.emplace_back(w,z);
#endif
 sort(W.begin(),W.end());W.erase(unique(W.begin(),W.end()),W.end());
 return W;
}
Core core(int R,int F){
 vector<RR>W[3];int e=0,i=0;
 for(int j=0;j<3;j++){
  W[j]=arm(j,R,F,e,i);
  i+=A[j];e+=A[j]+(j<2?1:0);
 }
 assert(e==6&&i==4);
 Core C{R,F,{}};
 for(auto[a,b]:W[0])for(auto[c,d]:W[1])for(auto[k,l]:W[2])
  if(!R||(b^d^l))C.words.push_back(a+c+k);
 sort(C.words.begin(),C.words.end());C.words.erase(unique(C.words.begin(),C.words.end()),C.words.end());
 return C;
}
void prepare(){
 for(int f=0;f<64;f++)noRare[f]=core(0,f);
 for(int R=0;R<64;R++)if(popcount(unsigned(R))>=3)
  for(int F=0;F<64;F++)if((F&R)==R) allCore.push_back(core(R,F));
 assert(allCore.size()==233);
}
vector<pair<int,int>> options(int stem,int flag){
 vector<pair<int,int>> L;
 for(int in=0;in<3;in++)if(in!=stem){
  int jr=3-stem-in;
  for(int c=0;c<3;c++)if((c!=in)==bool(flag&1))
   for(int d=0;d<3;d++)if((d!=jr)==bool(flag&2))L.emplace_back(c,d);
 }
 sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
 return L;
}
uint64_t next(uint64_t&s){s^=s>>12;s^=s<<25;s^=s>>27;return s*2685821657736338717ULL;}
constexpr int N=36;
vector<array<array<Word,N>,16>> samples;
void batch(){
 samples.resize(allCore.size());
 for(size_t j=0;j<allCore.size();j++){
  auto &W=allCore[j].words;
  if(W.empty())continue;
  for(int M=0;M<16;M++){
   uint64_t seed=0x32a0ab34e6ec2b07ULL+19283*j+M;
#ifdef AUDIT
   seed=0x97b494b85ad1427fULL+77363*j+M;
#endif
   for(auto &a:samples[j][M]){
    auto w=W[next(seed)%W.size()];
    int z=w;
    for(int i=0;i<4;i++)if(M>>i&1){
     int old=digits[w][i],b=(old+1+(next(seed)&1))%3;
     z+=(b-old)*P[i];
    }
    a=z;
   }
  }
 }
}
bool exhaust(Core const&C,int M,array<bool,729> const&table){
 for(auto w:C.words){
  auto f=[&](auto const&self,int z,unsigned mask)->bool{
   if(!mask)return table[z];
   int i=countr_zero(mask);mask&=mask-1;
   int a=digits[w][i];
   for(int b=0;b<3;b++)if(a!=b)
    if(self(self,z+(b-a)*P[i],mask))return true;
   return false;
  };
  if(f(f,w,M))return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==4||argc==5);
 for(int j=0;j<3;j++)A[j]=atoi(argv[1+j]);
 assert(A[0]<=A[1]&&A[0]+A[1]+A[2]==4);
 if(argc==5)detail.open(argv[4]);
 init(1);prepare();batch();
 cout<<"shape "<<A[0]<<" "<<A[1]<<" "<<A[2]<<" roles "<<reps.size()
     <<" rare-flag contexts "<<allCore.size()<<" rank-good words "<<count(rank_good.begin(),rank_good.end(),1)<<endl;
 int empty=0;uint64_t sum=0;
 for(auto&C:allCore){
  if(C.words.empty())empty++;
  sum+=C.words.size();
  if(detail.is_open()){
   detail<<C.rare<<' '<<C.flags<<' ';
   for(auto w:C.words)detail<<w<<' ';
   detail<<'\n';
  }
 }
 if(detail.is_open()){
  for(auto&C:noRare){detail<<C.flags<<' ';for(auto w:C.words)detail<<w<<' ';detail<<'\n';}
  for(auto const&r:reps){for(int v:r)detail<<v<<' ';detail<<'\n';}
  for(int i=0;i<6561;i++)if(rank_good[i])detail<<i<<' ';
  detail<<'\n';
 }
 cout<<"total rare cohort words "<<sum<<" empty contexts "<<empty<<endl;
 uint64_t checked=0,back=0,locked=0,fail=0;
 for(auto const&r:reps)for(int t=0;t<16;t++){
  array<bool,729>T{};
  for(int w=0;w<729;w++){
   auto &H=digits[w];int z=0;
   for(int i=0;i<4;i++)z+=H[i]*P[r[i]];
   for(auto[x,y]:options(H[4],t&3))
    for(auto[k,l]:options(H[5],t>>2))
     if(rank_good[z+x*P[r[4]]+y*P[r[5]]+k*P[r[6]]+l*P[r[7]]])T[w]=true;
  }
  array<int8_t,1024> rankFailure{};
  for(size_t j=0;j<allCore.size();j++)for(int f=0;f<16;f++){
   checked++;
   bool ok=false;
   if(!allCore[j].words.empty())
    for(int h:samples[j][f])if(T[h]){ok=true;break;}
   if(!ok){
    back++;
    if(!exhaust(allCore[j],f,T)){
     int k=(allCore[j].flags<<4)|f;
     int &F=allCore[j].flags;
     if(!rankFailure[k])rankFailure[k]=exhaust(noRare[F],f,T)?1:-1;
     if(rankFailure[k]<0){locked++;continue;}
     fail++;
     cout<<"HARD "<<allCore[j].rare<<" "<<allCore[j].flags<<" "<<f<<" "<<t;
     for(int x:r)cout<<" "<<x;
     cout<<endl;
    }
   }
  }
 }
 cout<<"checked "<<checked<<" exact fallback "<<back<<" rank-absent "<<locked<<" nonzero-hard "<<fail<<endl;
}
