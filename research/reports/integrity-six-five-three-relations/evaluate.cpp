#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <map>
#include "shape.h"
using namespace std;
constexpr int M=67;
array<mpz_class,M+1> fac;
mpz_class ratio[M+1][M+1];
unsigned long cb[32][32]{};
array<array<int,5>,120> pos{};
int oc=0;
array<bool,10> compare{};
array<array<int,120>,10> orientation{};
using P=array<U,120>;
unordered_map<U,P> lp,up;
struct Cell{mpz_class exact; W prefix; unsigned shift;};
unordered_map<W,Cell> memo;
void init(const Shape& shape){
 fac[0]=1;
 for(int i=1;i<=M;i++)fac[i]=i*fac[i-1];
 for(int i=0;i<=M;i++)for(int j=0;j<=i;j++)ratio[i][j]=fac[i]/fac[j];
 cb[0][0]=1;
 for(int i=1;i<32;i++){cb[i][0]=1;for(int j=1;j<=i;j++)cb[i][j]=cb[i-1][j]+cb[i-1][j-1];}
 array<int,5> p{0,1,2,3,4};int o=0;
 int pidx=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)
  compare[pidx++]=!has(shape.before[i],j)&&!has(shape.before[j],i);
 do{
  array<int,5> pp{};for(int a=0;a<5;a++)pp[p[a]]=a;
  bool okay=true;
  for(int j=0;j<5;j++)for(U v=shape.before[j];v;)if(pp[pop(v)]>=pp[j])okay=false;
  if(!okay)continue;pos[o]=pp;int k=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)orientation[k++][o]=pos[o][i]<pos[o][j];
  ++o;
 }while(next_permutation(p.begin(),p.end()));
 oc=o;
}
const P& profile(U mask,bool upper){
 auto &D=upper?up:lp;
 if(auto f=D.find(mask);f!=D.end())return f->second;
 P r{};
 for(U t=mask;t;t&=t-1){int support=__builtin_ctz(t);assert(support);
  for(int o=0;o<oc;o++){int z=upper?4:0;
   for(int i=0;i<5;i++)if(support>>i&1)z=upper?min(z,pos[o][i]):max(z,pos[o][i]);
   r[o]+=U(1)<<(5*z);
  }
 }
 return D.emplace(mask,move(r)).first->second;
}
const Cell& chamber(U a,U b){
 W key=W(a)|(W(b)<<25);
 if(auto f=memo.find(key);f!=memo.end())return f->second;
 array<mpz_class,M+1> v{},w{};v[0]=1;int old=0;
 for(int h=0;h<5;h++,a>>=5,b>>=5){
  int x=a&31,y=b&31;
  const int deg=old+x+y+1;assert(deg<=M);
  for(int i=0;i<=deg;i++)w[i]=0;
  for(int i=0;i<=old;i++)if(v[i]!=0){
   for(int j=0;j<=y;j++){
    const int k=i+x+j;
    mpz_class term=v[i]*ratio[k][i]*cb[y][j];
    if(j&1)w[k+1]-=term;else w[k+1]+=term;
   }
  }
  v.swap(w);old=deg;
 }
 mpz_class t=0;for(int i=0;i<=old;i++)if(v[i]!=0)t+=v[i]*ratio[old][i];
 assert(t>0);
 const auto len=mpz_sizeinbase(t.get_mpz_t(),2);
 const unsigned shift=len>52?unsigned(len-52):0;
 mpz_class m;
 mpz_fdiv_q_2exp(m.get_mpz_t(),t.get_mpz_t(),shift);
 return memo.emplace(key,Cell{move(t),m.get_ui(),shift}).first->second;
}

using Polynomial = vector<pair<U,int>>;
map<Polynomial,int> polynomial_ids;
vector<Polynomial> polynomial_list;
vector<unordered_map<W,Cell>> weighted_cache;
vector<array<int,120>> mid_profile;
void setup_mid(const Shape& shape){
 mid_profile.resize(U(1)<<shape.middle.size());
 for(U m=1;m<mid_profile.size();++m){
  auto chosen=shape.chosen(m);
  for(int h=0;h<oc;h++){
   map<U,int> pol{{0,1}};
   for(auto [d,u]:chosen){
    int lo=0,hi=4;
    for(U q=d;q;)lo=max(lo,pos[h][pop(q)]);
    for(U q=u;q;)hi=min(hi,pos[h][pop(q)]);
    assert(lo<hi);
    map<U,int> next;
    for(auto [a,b]:pol){next[a+(U(1)<<(5*hi))]+=b;next[a+(U(1)<<(5*lo))]-=b;}
    pol.swap(next);
   }
   Polynomial key;for(auto [a,b]:pol)if(b)key.emplace_back(a,b);
   if(auto f=polynomial_ids.find(key);f!=polynomial_ids.end())mid_profile[m][h]=f->second;
   else{
    int id=polynomial_list.size();polynomial_ids.emplace(key,id);
    polynomial_list.push_back(move(key));mid_profile[m][h]=id;
   }
  }
 }
 weighted_cache.resize(polynomial_list.size());
}
const Cell& weighted(U a,U b,int idx){
 W key=W(a)|(W(b)<<25);
 auto&D=weighted_cache[idx];
 if(auto f=D.find(key);f!=D.end())return f->second;
 mpz_class t=0;
 for(auto [delta,co]:polynomial_list[idx])t+=chamber(a+delta,b).exact*co;
 assert(t>0);
 const auto len=mpz_sizeinbase(t.get_mpz_t(),2);
 const unsigned shift=len>52?unsigned(len-52):0;
 mpz_class m;
 mpz_fdiv_q_2exp(m.get_mpz_t(),t.get_mpz_t(),shift);
 return D.emplace(key,Cell{move(t),m.get_ui(),shift}).first->second;
}
int main(int argc,char** argv){
 if(argc<2)return 2; Shape shape(argv[1]);init(shape);setup_mid(shape);bool print=argc>2&&string(argv[2])=="--rows";
 W rows=0,found=0,certified=0,fallback=0;array<W,M+1> hist{};
 for(U t,m,mid;cin>>t>>m>>mid;){
  auto &L=profile(t,false),&U=profile(m,true);
  array<const Cell*,120> val{};
  unsigned sh=0;
  for(int p=0;p<oc;p++){val[p]=mid?&weighted(U[p],L[p],mid_profile.at(mid)[p]):&chamber(U[p],L[p]);sh=max(sh,val[p]->shift);}
  bool hit=false;
  if(!print){
   array<W,120> weights{};
   W all=0;
   for(int o=0;o<oc;o++){unsigned d=sh-val[o]->shift;weights[o]=d>=64?0:val[o]->prefix>>d;all+=weights[o];}
   for(int k=0;k<10;k++)if(compare[k]){
    W p=0;for(int o=0;o<oc;o++)p+=weights[o]*orientation[k][o];
    // These are floor(w/2^sh) exactly. Actual scaled Z and pair
    // count are in [all,all+oc) and [p,p+oc), respectively.
    if(3*p>=all+oc&&3*(p+oc)<=2*all){hit=true;certified++;break;}
   }
  }
  if(!hit){
   fallback++;
   mpz_class all=0;for(int o=0;o<oc;o++)all+=val[o]->exact;
   if(print){
    mpz_class p=0;for(int o=0;o<oc;o++)if(orientation[3][o])p+=val[o]->exact;
    cout<<t<<" "<<m<<" "<<mid<<" "<<all<<" "<<p<<"\n";
   }
   for(int k=0;k<10;k++)if(compare[k]){
    mpz_class p=0;for(int o=0;o<oc;o++)if(orientation[k][o])p+=val[o]->exact;
    if(all<=3*p&&3*p<=2*all){hit=true;break;}
   }
  }
  if(hit)found++;else if(!print)cout<<t<<" "<<m<<" "<<mid<<"\n";
  hist[5+sz(mid)+__builtin_popcount(t)+__builtin_popcount(m)]++;rows++;
 }
 cerr<<"rows "<<rows<<" balanced-anchor "<<found<<" unresolved "<<rows-found<<" memo "<<memo.size()<<" hist";
 for(int i=0;i<=M;i++)if(hist[i])cerr<<" "<<i<<":"<<hist[i];
 cerr<<" dyadic "<<certified<<" exact fallback "<<fallback<<"\n";
}
