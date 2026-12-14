#define main copied_main
#include "batch_callbacks.cc"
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
 mpz_class linear_prod=prod(smallpr,0,smallpr.size());
 const auto chunk=max<size_t>(4,mpz_sizeinbase(linear_prod.get_mpz_t(),2)/(2*max<int>(1,64-__builtin_clzll(AH))));
 size_t nl=1;while(nl<chunk)nl*=2;
 Queue mid(linear_prod,nl);
 vector<V> source;source.reserve(nl);
 auto ss=sf(rt(H,3));
 V generated=0,second=0,rootHits=0;
 auto third=[&](V a){
   ++second;
   if(getenv("TRACE_SECOND"))cout<<"SURVIVOR "<<a<<endl;
   U y=U(a)*a+1;
   if(a%2)y/=2;
   if(smallpower(y)){++rootHits;cout<<"QUARTIC "<<a<<" "<<out(y)<<endl;}
   else batch.add(y,false);
 };
 mid.on_slot=[&](size_t i){third(source.at(i));};
 constexpr V WM=9ULL*25*49*121*169*289*361*529;
 auto passwheel=[](V x){
   V z=x%WM;
   for(V p:{3,5,7,11,13,17,19,23})if(z%p==0&&z%(p*p))return false;
   return true;
 };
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
    if(!passwheel(x))continue;
    if(smallpower(x))third(a);
    else{
     source.push_back(a);
     mid.add(x,false);
     if(mid.ns.empty())source.clear();
    }
   }
  }
  if(two>H/2)break;
  two*=2;
 }
 mid.flush();
 batch.flush();
 cout<<"QUARTIC_ROOTS "<<AL<<' '<<AH<<" generated="<<generated<<" second_ok="<<second
     <<" third_root_hits="<<rootHits<<" third_batch_hits="<<batch.hits<<endl;
 assert(second==rootHits+batch.tested);
}
