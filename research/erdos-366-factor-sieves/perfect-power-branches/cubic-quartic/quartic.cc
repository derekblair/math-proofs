#define main copied_main
#include "batch.cc"
#undef main
int main(int argc,char**argv){
 assert(argc>=3&&argc<=4);
 V AL=stoull(argv[1]),AH=stoull(argv[2]);assert(AL>=2&&AL<=AH&&AH<=10000000000000000ULL);
 V L=AL-1,H=AH-1;
 auto smallpr=primes(rt(U(AH)+1,5));
 const U hi=U(AH)*AH+1;
 auto pr=primes(rt(hi,5));
 mpz_class prodP=prod(pr,0,pr.size());
 size_t lg=argc==4?stoul(argv[3]):14;
 assert(lg>0&&lg<=20);
 Queue batch(prodP,1U<<lg);
 auto ss=sf(rt(H,3));
 V generated=0,second=0,rootHits=0;
 for(V two=1;two<=H;){
  const V ll=(L+two-1)/two,hh=H/two;
  for(V v:ss){
   if(v%2==0)continue;
   const V v3=v*v*v;
   if(v3>hh)break;
   V u=rt((ll-1)/v3,2)+1,lim=rt(hh/v3,2);
   if(u%2==0)++u;
   for(;u<=lim;u+=2){
    V m=two*v3*u*u,a=m+1;
    ++generated;
    V x=a+1;
    x>>=__builtin_ctzll(x);
    if(!smallpower(x)&&!bytrial(x,smallpr))continue;
    ++second;
    if(getenv("TRACE_SECOND"))cout<<"SURVIVOR "<<a<<endl;
    U y=U(a)*a+1;
    if(a%2)y/=2;
    if(smallpower(y)){++rootHits;cout<<"QUARTIC "<<a<<" "<<out(y)<<endl;}
    else batch.add(y,false);
   }
  }
  if(two>H/2)break;
  two*=2;
 }
 batch.flush();
 cout<<"QUARTIC_ROOTS "<<AL<<' '<<AH<<" generated="<<generated<<" second_ok="<<second
     <<" third_root_hits="<<rootHits<<" third_batch_hits="<<batch.hits<<endl;
 assert(second==rootHits+batch.tested);
}
