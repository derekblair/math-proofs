#define main copied_main
#include "batch_callbacks.cc"
#undef main
#include <array>
#include <map>
#include <memory>

static const map<int,vector<int>> ds={
 {3,{2+1}}, {4,{2,4}}, {5,{5}}, {6,{2,3,6}},
 {8,{2,4,8}}, {10,{2,5,10}}, {12,{2,3,4,6,12}}
};
static int degree(int d){return d==2?1:(d==3||d==4||d==6)?2:4;}
static U phi(int d,V a){
 const U x=a, y=x*x, z=y*x, w=y*y;
 switch(d){
  case 2:return x+1;
  case 3:return y+x+1;
  case 4:return y+1;
  case 5:return w+z+y+x+1;
  case 6:return y-x+1;
  case 8:return w+1;
  case 10:return w-z+y-x+1;
  case 12:return w-y+1;
  default:abort();
 }
}
static U maximum(int degree,V A){return pw(U(A)+1,degree);}
static unsigned bits(U n){unsigned a=0;while(n){n>>=1;++a;}return a;}
static bool wheel(U n){
 constexpr V W=44100ULL*121*169*289*361*529;
 const V q=n%W;
 for(V p:{2,3,5,7,11,13,17,19,23})
   if(q%p==0&&q%(p*p)!=0)return false;
 return true;
}
int main(int argc,char**argv){
 assert(argc==4);
 int k=atoi(argv[1]);
 V L=stoull(argv[2]),H=stoull(argv[3]);
 auto order=ds.at(k);
 vector<int> bad;
 for(int p:{2,3,5})if(k%p==0)bad.push_back(p);
 const int deg=degree(order.back()),s=order.size();
 assert(L>=2&&L<=H&&H<=(deg==2?10000000000000000ULL:1000000000ULL));
 array<mpz_class,5> P;
 for(int d:{1,2,4})if(any_of(order.begin(),order.end(),[=](int f){return degree(f)==d;})){
   auto pp=primes(rt(maximum(d,H),5));
   P[d]=prod(pp,0,pp.size());
 }
 vector<unique_ptr<Queue>> Q(s);
 vector<vector<V>> source(s);
 vector<V> tested(s),passed(s),accepted(s);
 V generated=0,exception_good=0,sols=0;
 U sum=0;
 for(int i=0;i<s;i++){
  int d=degree(order[i]);size_t cap=1;
  size_t q=max<size_t>(4,mpz_sizeinbase(P[d].get_mpz_t(),2)/max<unsigned>(1,bits(maximum(d,H))));
  while(cap<q)cap*=2;
  Q[i]=make_unique<Queue>(P[d],cap);source[i].reserve(cap);
 }
 function<void(int,V)> check;
 check=[&](int i,V a){
   if(i==s){
    ++sols;
    mpz_class n=z(a),r;mpz_pow_ui(r.get_mpz_t(),n.get_mpz_t(),k);r-=1;
    cout<<"SUCCESS "<<k<<' '<<a<<' '<<r<<endl;return;
   }
   ++tested[i];U r=phi(order[i],a);
   for(unsigned p:bad)while(r%p==0)r/=p;
   if(!wheel(r))return;
   ++accepted[i];
   if(smallpower(r)){++passed[i];check(i+1,a);return;}
   source[i].push_back(a);Q[i]->add(r,false);
   if(Q[i]->ns.empty())source[i].clear();
 };
 for(int i=0;i<s;i++)Q[i]->on_slot=[&,i](size_t j){++passed[i];check(i+1,source[i].at(j));};
 auto check_all=[&](V a){
   ++generated;sum+=a;
   for(unsigned p:bad){
     int e=0;U q=a-1;
     while(q%p==0){q/=p;++e;}
     if(e==1)for(int d:order){if(phi(d,a)%p==0){++e;break;}}
     if(e==0){for(int d:order){
        q=phi(d,a);
        while(q%p==0&&e<2){q/=p;++e;}
        if(e>=2)break;
     }}
     if(e==1)return;
   }
   ++exception_good;check(0,a);
 };
 auto clean=[&](V n){
   for(unsigned p:bad)if(n%p==0)return false;
   return true;
 };
 const V Lo=L-1,Hi=H-1;
 vector<V> scaling;
 function<void(int,V)> smooth=[&](int i,V n){
   if(i==(int)bad.size()){scaling.push_back(n);return;}
   for(V z=n;;){smooth(i+1,z);if(z>Hi/bad[i])break;z*=bad[i];}
 };
 smooth(0,1);sort(scaling.begin(),scaling.end());
 auto sqfree=sf(rt(Hi,3));
 for(V g:scaling){
   V lo=(Lo+g-1)/g, hi=Hi/g;
   for(V v:sqfree){
     V v3=v*v*v;if(v3>hi)break;
     if(!clean(v))continue;
     for(V u=rt((lo-1)/v3,2)+1,end=rt(hi/v3,2);u<=end;++u)
       if(clean(u))check_all(g*u*u*v3+1);
   }
 }
 for(int i=0;i<s;i++)Q[i]->flush();
 cout<<"POWER "<<k<<" bases "<<L<<' '<<H<<" candidates "<<generated
   <<" sum "<<out(sum)<<" exception_ok "<<exception_good<<" answers "<<sols<<endl;
 for(int i=0;i<s;i++)cout<<"PHI "<<order[i]<<" tested "<<tested[i]
  <<" wheel "<<accepted[i]<<" pass "<<passed[i]<<endl;
}
