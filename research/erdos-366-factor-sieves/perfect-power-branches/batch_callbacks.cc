#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <functional>
#include <numeric>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using U=__uint128_t;
using V=uint64_t;
static U pw(U a,int e){U p=1;for(;e--;p*=a){}return p;}
static U parse(const char*s){U v=0;while(*s){assert(*s>='0'&&*s<='9');v=10*v+(*s++-'0');}return v;}
static string out(U x){string s;do{s.push_back('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
static V rt(U n,int k){
 if(!n)return 0;
 V x=V(k==2?sqrtl((long double)n):k==3?cbrtl((long double)n):powl((long double)n,1.L/k));
 while(pw(U(x)+1,k)<=n)++x;
 while(pw(x,k)>n)--x;
 return x;
}
static mpz_class z(U n){
 mpz_class r;mpz_import(r.get_mpz_t(),1,1,sizeof(U),0,0,&n);return r;
}
static bool smallpower(U n){
 static const V sq=[](){V mask=0;for(unsigned i=0;i<64;i++)mask|=1ULL<<((i*i)&63);return mask;}();
 static const V cu=[](){V mask=0;for(unsigned i=0;i<63;i++)mask|=1ULL<<((i*i*i)%63);return mask;}();
 return ((sq>>V(n&63)&1)&&pw(rt(n,2),2)==n)||((cu>>V(n%63)&1)&&pw(rt(n,3),3)==n);
}
static vector<unsigned> primes(unsigned b){
 vector<bool>s(b+1);vector<unsigned>p;
 for(unsigned i=2;i<=b;i++)if(!s[i]){
  p.push_back(i);
  if(V(i)*i<=b)for(unsigned j=i*i;j<=b;j+=i)s[j]=true;
 }
 return p;
}
static vector<unsigned> sf(unsigned b){
 vector<bool>s(b+1);vector<unsigned>p;
 for(unsigned i=2;V(i)*i<=b;i++)for(unsigned j=i*i;j<=b;j+=i*i)s[j]=true;
 for(unsigned i=1;i<=b;i++)if(!s[i])p.push_back(i);
 return p;
}
static mpz_class prod(const vector<unsigned>&p,size_t l,size_t r){
 if(l==r)return 1;
 if(l+1==r)return p[l];
 size_t m=(l+r)/2;return prod(p,l,m)*prod(p,m,r);
}
struct Queue {
 vector<U> ns;
 vector<bool> oriented;
 vector<mpz_class> tree;
 const mpz_class& all;
 size_t capac;
 function<void(size_t)> on_slot;
 V tested=0, hits=0;
 explicit Queue(const mpz_class&all,size_t s):all(all),capac(s){ns.reserve(s);}
 void emit(U n,bool rev){++hits;cout<<(rev?"REV ":"FWD ")<<out(n)<<"\n";}
 void leaf(size_t i,const mpz_class&r){
  ++tested;
  const mpz_class &n=tree[i];
  mpz_class g,g2,h,rem;
  mpz_gcd(g.get_mpz_t(),n.get_mpz_t(),r.get_mpz_t());
  g2=g*g;
  if(!mpz_divisible_p(n.get_mpz_t(),g2.get_mpz_t()))return;
  // Exponent 128 dominates valuations of positive 128-bit inputs.
  mpz_powm_ui(h.get_mpz_t(),g.get_mpz_t(),128,n.get_mpz_t());
  mpz_gcd(g2.get_mpz_t(),h.get_mpz_t(),n.get_mpz_t());
  mpz_divexact(rem.get_mpz_t(),n.get_mpz_t(),g2.get_mpz_t());
  if(mpz_perfect_square_p(rem.get_mpz_t())||mpz_root(h.get_mpz_t(),rem.get_mpz_t(),3)){
    if(on_slot){++hits;on_slot(i-capac);}
    else emit(ns[i-capac],oriented[i-capac]);
  }
 }
 void descend(size_t i,const mpz_class&r){
  if(tree[i]==1)return;
  mpz_class x;
  mpz_mod(x.get_mpz_t(),r.get_mpz_t(),tree[i].get_mpz_t());
  if(i>=capac)leaf(i,x);
  else{descend(2*i,x);descend(2*i+1,x);}
 }
 void flush(){
  if(ns.empty())return;
  tree.resize(2*capac,1);
  for(size_t j=0;j<capac;j++)tree[capac+j]=j<ns.size()?z(ns[j]):mpz_class(1);
  for(size_t i=capac-1;i;i--)tree[i]=tree[2*i]*tree[2*i+1];
  // n=1 is handled before batching, so tree[i]=1 here marks empty padding.
  descend(1,all);
  ns.clear();oriented.clear();
 }
 void add(U n,bool rev){assert(n>1);ns.push_back(n);oriented.push_back(rev);if(ns.size()==capac)flush();}
};
static bool bytrial(U n,const vector<unsigned>&p){
 for(V q:p){
  if(n%q)continue;
  n/=q;
  if(n%q)return false;
  do{n/=q;}while(n%q==0);
  if(n==1)return true;
 }
 return smallpower(n);
}
int main(int argc,char**argv){
 assert(4<=argc&&argc<=6); string mode=argv[1];assert(mode=="batch"||mode=="trial");
 const bool skip_cubes=argc==6&&string(argv[5])=="noncubes";
 const bool forwards_only=skip_cubes||(argc==6&&string(argv[5])=="forward");
 U L=parse(argv[2]),X=parse(argv[3]);
 assert(L>=1&&L<=X&&X<=pw(10,27));
 const U hi=X+1;
 const V B=rt(hi,5), W=44100;
 assert(pw(U(B)+1,5)>hi);
 auto pr=primes(B);
 auto BC=sf(rt(hi,4)),CC=sf(rt(hi,5));
 mpz_class primeProd=prod(pr,0,pr.size());
 const int lg=argc>4?atoi(argv[4]):11;assert(1<=lg&&lg<=20);
 Queue q(primeProd,1U<<lg);
 vector<bool> w(W,true);
 for(V i=0;i<W;i++)for(V p:{2,3,5,7})if(i%p==0&&i%(p*p)!=0)w[i]=false;
 V gen=0, ignoredCubes=0, acceptedWheel=0, small=0, reverseHits=0, forwardHits=0;
 auto check=[&](U n,bool reversed){
  constexpr V WM=44100ULL*121*169*289*361*529;
  const V v=n%WM;
  if(!w[v%W] || (v%11==0 && v%121) || (v%13==0 && v%169) ||
       (v%17==0 && v%289) || (v%19==0 && v%361) || (v%23==0 && v%529))return;
  ++acceptedWheel;
  if(smallpower(n)){
   ++small;
   if(reversed)++reverseHits;else ++forwardHits;
   cout<<(reversed?"REV ":"FWD ")<<out(n)<<"\n";
  }else if(mode=="batch")q.add(n,reversed);
  else if(bytrial(n,pr))q.emit(n,reversed);
 };
 for(V c:CC){const U cp=pw(c,5),m=hi/cp;
   for(V b:BC){const U bp=pw(b,4);if(bp>m)break;if(gcd(b,c)!=1)continue;
    const U base=bp*cp;
    V lo=rt((forwards_only?L:L-1)/base,3)+1, lim=rt(hi/base,3);
    if(skip_cubes&&base==1){if(lim>=lo)ignoredCubes+=lim-lo+1;continue;}
    U n=base*pw(lo,3), dist=base*(3*U(lo)*lo+3*U(lo)+1), dd=base*(6*U(lo)+6), ddd=base*6;
    for(V a=lo;a<=lim;a++,n+=dist,dist+=dd,dd+=ddd){
     ++gen;
     if(n>L)check(n-1,false);
     if(!forwards_only&&n<hi)check(n+1,true);
    }
   }
 }
 q.flush();
 cout<<"L="<<out(L)<<" X="<<out(X)<<" P="<<pr.size()<<" cube_full="<<gen
     <<" ignored_cubes="<<ignoredCubes<<" candidates_after_wheel="<<acceptedWheel<<" perfect_square_or_cube="<<small
     <<" batch_tested="<<q.tested<<" other_hits="<<q.hits
     <<" forward_root_hits="<<forwardHits<<" reverse_root_hits="<<reverseHits<<endl;
 return 0;
}
