#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
constexpr int M=67;
array<mpz_class,M+1> fac;
mpz_class ratio[M+1][M+1];
unsigned long cb[32][32]{};
array<array<int,5>,60> pos{};
array<array<int,60>,10> orientation{};
using P=array<U,60>;
unordered_map<U,P> lp,up;
struct Cell{mpz_class exact; W prefix; unsigned shift;};
unordered_map<W,Cell> memo;
void init(){
 fac[0]=1;
 for(int i=1;i<=M;i++)fac[i]=i*fac[i-1];
 for(int i=0;i<=M;i++)for(int j=0;j<=i;j++)ratio[i][j]=fac[i]/fac[j];
 cb[0][0]=1;
 for(int i=1;i<32;i++){cb[i][0]=1;for(int j=1;j<=i;j++)cb[i][j]=cb[i-1][j]+cb[i-1][j-1];}
 array<int,5> p{0,1,2,3,4};int o=0;
 do{array<int,5> pp{};for(int a=0;a<5;a++)pp[p[a]]=a;if(pp[0]>pp[1])continue;pos[o]=pp;int k=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)orientation[k++][o]=pos[o][i]<pos[o][j];o++;
 }while(next_permutation(p.begin(),p.end()));
}
const P& profile(U mask,bool upper){
 auto &D=upper?up:lp;
 if(auto f=D.find(mask);f!=D.end())return f->second;
 P r{};
 for(U t=mask;t;t&=t-1){int support=__builtin_ctz(t);assert(support);
  for(int o=0;o<60;o++){int z=upper?4:0;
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

unordered_map<W,Cell> mids;
const Cell& weighted(U a,U b,int x,int y){
 W key=W(a)|(W(b)<<25)|(W(x+5*y)<<50);
 if(auto f=mids.find(key);f!=mids.end())return f->second;
 mpz_class t = chamber(a+(U(1)<<(5*y)),b).exact;
 t -= chamber(a+(U(1)<<(5*x)),b).exact;
 assert(t>0);
 const auto len=mpz_sizeinbase(t.get_mpz_t(),2);
 const unsigned shift=len>52?unsigned(len-52):0;
 mpz_class m;
 mpz_fdiv_q_2exp(m.get_mpz_t(),t.get_mpz_t(),shift);
 return mids.emplace(key,Cell{move(t),m.get_ui(),shift}).first->second;
}
int main(int argc,char** argv){
 init();bool print=argc>1&&string(argv[1])=="--rows";
 W rows=0,found=0,certified=0,fallback=0;array<W,M+1> hist{};
 for(U t,m,mid;cin>>t>>m>>mid;){
  auto &L=profile(t,false),&U=profile(m,true);
  array<const Cell*,60> val{};
  unsigned sh=0;
  for(int p=0;p<60;p++){val[p]=mid?&weighted(U[p],L[p],pos[p][0],pos[p][1]):&chamber(U[p],L[p]);sh=max(sh,val[p]->shift);}
  bool hit=false;
  if(!print){
   array<W,60> weights{};
   W all=0;
   for(int o=0;o<60;o++){unsigned d=sh-val[o]->shift;weights[o]=d>=64?0:val[o]->prefix>>d;all+=weights[o];}
   for(int k=1;k<10;k++){
    W p=0;for(int o=0;o<60;o++)p+=weights[o]*orientation[k][o];
    // These are floor(w/2^sh) exactly. Actual scaled Z and pair
    // count are in [all,all+60) and [p,p+60), respectively.
    if(3*p>=all+60&&3*(p+60)<=2*all){hit=true;certified++;break;}
   }
  }
  if(!hit){
   fallback++;
   mpz_class all=0;for(int o=0;o<60;o++)all+=val[o]->exact;
   for(int k=1;k<10;k++){
    mpz_class p=0;for(int o=0;o<60;o++)if(orientation[k][o])p+=val[o]->exact;
    if(print&&k==1)cout<<t<<" "<<m<<" "<<mid<<" "<<all<<" "<<p<<"\n";
    if(all<=3*p&&3*p<=2*all){hit=true;break;}
   }
  }
  if(hit)found++;else if(!print)cout<<t<<" "<<m<<" "<<mid<<"\n";
  hist[5+mid+__builtin_popcount(t)+__builtin_popcount(m)]++;rows++;
 }
 cerr<<"rows "<<rows<<" balanced-anchor "<<found<<" unresolved "<<rows-found<<" memo "<<memo.size()<<" hist";
 for(int i=0;i<=M;i++)if(hist[i])cerr<<" "<<i<<":"<<hist[i];
 cerr<<" dyadic "<<certified<<" exact fallback "<<fallback<<"\n";
}
