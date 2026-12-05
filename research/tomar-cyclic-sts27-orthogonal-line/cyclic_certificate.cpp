#include <algorithm>
#include <array>
#include <tuple>
#include <numeric>
#include <map>
#include <set>
#include <bit>
#include <vector>
#include <cstdio>
#include <fstream>
#include <cstdint>
#include <cassert>
#include <iostream>
using namespace std;
using W=__uint128_t;
int low(W x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
W bit(int i){return W(1)<<i;}
int pop(W w){return popcount((uint64_t)w)+popcount((uint64_t)(w>>64));}
const uint32_t fullP=(1u<<27)-1;
const W fullB=(W(1)<<117)-1;
uint32_t block[117];array<W,27> byPoint={};W excluded[117];
vector<W> parallel;
uint64_t steps=0;
void pccover(uint32_t P,W V,W take){
 ++steps;
 if(!P){assert(pop(take)==9);parallel.push_back(take);return;}
 int m=999;W op=0;
 for(uint32_t p=P;p;p&=p-1){
   auto z=V&byPoint[countr_zero(p)];int n=pop(z);
   if(n<m){m=n;op=z;if(m<=1)break;}
 }
 for(;op;op&=op-1){int a=low(op);pccover(P^block[a],V&~excluded[a],take|bit(a));}
}
array<int,117> t1;
map<uint32_t,int> ids;
W act(W w,int pow){for(int c=0;c<pow;c++){W n=0;for(auto u=w;u;u&=u-1)n|=bit(t1[low(u)]);w=n;}return w;}
array<vector<W>,117> at;
map<W,vector<W>> lift;
set<vector<W>> done;
vector<W> selected;
uint64_t nraw=0,strong=0;
void rc(W R,bool raw){
 if(!R){
  vector<W> S;
  for(W z:selected){if(raw)S.push_back(z);else S.insert(S.end(),lift.at(z).begin(),lift.at(z).end());}
  assert(S.size()==13);
  ++nraw;sort(S.begin(),S.end());
  for(int c=1;c<27;c++){
   vector<W> T=S;
   for(auto &p:T)p=act(p,c);
   sort(T.begin(),T.end());
   if(T<S)return;
  }
  done.insert(S);
  return;
 }
 int best=99999;vector<W> poss;
 for(W left=R;left;left&=left-1){
  int b=low(left);vector<W>M;
  for(W t:at[b])if((t&R)==t){M.push_back(t);if(int(M.size())>=best)break;}
  int n=M.size();if(n<best){best=n;poss=move(M);if(n<=1)break;}
 }
 for(W z:poss){selected.push_back(z);rc(R^z,raw);selected.pop_back();}
}
bool factor(W U,const vector<W>& row){
 if(!U)return true;
 int best=1000;vector<W> opts;
 for(W a=U;a;a&=a-1){
  int i=low(a);vector<W> q;
  for(W t:row)if((t&bit(i))&&((t&U)==t))q.push_back(t);
  if(q.empty())return false;
  if(q.size()<(size_t)best){best=q.size();opts=move(q);if(best==1)break;}
 }
 for(W t:opts)if(factor(U^t,row))return true;
 return false;
}
int main(int argc,char**argv){
 assert(argc==3 || argc==4);
 bool all=argc==4;
 ifstream f(argv[1]);for(int i=0;i<117;i++){
  int a,b,c;f>>a>>b>>c;block[i]=(1u<<a)|(1u<<b)|(1u<<c);ids[block[i]]=i;
  byPoint[a]|=bit(i);byPoint[b]|=bit(i);byPoint[c]|=bit(i);
 }
 assert(ids.size()==117);
 for(int b=0;b<117;b++){
  t1[b]=ids.at(((block[b]<<1)&fullP)|(block[b]>>26));
  for(int j=0;j<117;j++)if(block[b]&block[j])excluded[b]|=bit(j);
 }
 pccover(fullP,fullB,0);
 for(W w:parallel){
  W p=act(w,9),q=act(p,9);
  if(all || w==p)lift[w]={w};
  else if(w<p&&w<q&&!(w&p)&&!(p&q)&&!(w&q)){
   auto [i,fresh]=lift.insert({w|p|q,{w,p,q}});
   // Distinct orbits with the same block union must remain separate options.
   if(!fresh){cerr<<"ORBIT COLLISION"<<endl;return 3;}
  }
 }
 for(auto &[z,m]:lift)for(W y=z;y;y&=y-1)at[low(y)].push_back(z);
 rc(fullB,all);
 cout<<argv[1]<<" parallel "<<parallel.size()<<" steps "<<steps<<" orbit atoms "<<lift.size()<<" raw resolutions "<<nraw<<" normalized "<<done.size()<<endl;
 uint64_t mask_cases=0,cases_with_trans=0,MAX=0,viable=0,orth=0,base_has=0;
 for(const auto& c:done){
  int owner[117];
  for(int j=0;j<13;j++)for(W u=c[j];u;u&=u-1)owner[low(u)]=j;
  map<int,vector<W>> tr;
  for(W z:parallel){
   int h=0;bool good=true;
   for(W k=z;k;k&=k-1){
    int b=1<<owner[low(k)];
    if(h&b){good=false;break;}h|=b;
   }
   if(good){assert(popcount((uint32_t)h)==9);tr[h].push_back(z);}
  }
  mask_cases+=715;cases_with_trans+=tr.size();
  bool any=false;
  static uint64_t ix=0;++ix;
  for(auto&[h,P]:tr){
   MAX=max(MAX,(uint64_t)P.size());
   W lhs=0,rhs=0;
   for(W z:P)lhs|=z;
   for(int i=0;i<13;i++)if(h>>i&1)rhs|=c[i];
   if(P.size()>=9){
    cout<<"LARGE "<<ix<<" "<<h<<" "<<P.size()<<" "<<(rhs&~lhs ? low(rhs&~lhs) : 1000)<<" "<<pop(rhs&~lhs);
    for(W t:P){cout<<" :";for(W z=t;z;z&=z-1)cout<<" "<<low(z);}
    cout<<endl;
   }
   if(lhs!=rhs)continue;
   ++viable;
   if(!factor(rhs,P))continue;
   ++orth;any=true;
  }
  base_has+=any;
 }
 cout<<argv[1]<<" cases "<<mask_cases<<" with trans "<<cases_with_trans<<" max trans "<<MAX<<" cover all "<<viable<<" orth "<<orth<<" bases with orth "<<base_has<<endl;
}
