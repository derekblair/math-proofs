#define main general_candidate_main
#include "batch.cc"
#undef main

static bool wheel_q(U q){
 // The product is 27059103482512229401 (> UINT64_MAX); both the
 // multiplication and the residue must stay in 128-bit arithmetic.
 constexpr U WM=U(49)*169*361*961*1369*1849*3721;
 static_assert(WM == U(2705910348251222940ULL)*10+1);
 static_assert(WM > UINT64_MAX);
 static_assert(WM%49==0 && WM%169==0 && WM%361==0 && WM%961==0
               && WM%1369==0 && WM%1849==0 && WM%3721==0);
 const U x=q%WM;
 return !((x%7==0&&x%49)||(x%13==0&&x%169)||(x%19==0&&x%361)
       ||(x%31==0&&x%961)||(x%37==0&&x%1369)||(x%43==0&&x%1849)||(x%61==0&&x%3721));
}

int main(int argc,char**argv){
 assert(argc>=4&&argc<=5);
 bool rev=string(argv[1])=="rev";
 assert(rev||string(argv[1])=="fwd");
 V AL=stoull(argv[2]),AH=stoull(argv[3]);
 assert(2<=AL&&AL<=AH&&AH<=10000000000000000ULL);
 V L=rev?AL+1:AL-1, H=rev?AH+1:AH-1;
 const U bound=U(AH)*AH+AH+1;
 const V B=rt(bound,5);
 auto ps=primes(B);
 // Keep all primes in this generic test for an audit independent of the cyclotomic prime restriction.
 mpz_class all=prod(ps,0,ps.size());
 size_t lg=argc==5?stoul(argv[4]):14;
 assert(lg>0&&lg<=20);
 Queue q(all,1ULL<<lg);
 auto ss=sf(rt(H,3));
 V c=0,w=0,rootHits=0,orientedA=0;
 U checksum=0;
 // q contains enough information to reconstruct a (within a selected orientation):
 // q_raw is a^2 ± a + 1, and divide by 3 precisely when m has a factor 3.
 // The reported leaf value is the tested factor; the host can verify any hit by searching the two roots.
 for(V three=1;three<=H;){
  const V smallL=(L+three-1)/three,smallH=H/three;
  for(auto v:ss){
   if(v%3==0)continue;
   const V v3=V(v)*v*v;
   if(v3>smallH)break;
   V lo=rt((smallL-1)/v3,2)+1,hi=rt(smallH/v3,2);
   for(V u=lo;u<=hi;++u){
    if(u%3==0)continue;
    const V m=three*v3*u*u;
    const V a=rev?m-1:m+1;
    ++c;checksum+=a;
    U raw=U(a)*a+(rev?-U(a):U(a))+1;
    assert((raw%3==0)==(three>1));
    const U n=three>1?raw/3:raw;
    if(!wheel_q(n))continue;
    ++w;
    if(smallpower(n)){++rootHits;cout<<"PURE "<<a<<" "<<out(n)<<endl;}
    else q.add(n,rev);
   }
  }
  if(three>H/3)break;
  three*=3;
 }
 q.flush();
 cout<<"ROOTS "<<AL<<' '<<AH<<" total="<<c<<" sum="<<out(checksum)<<" wheel="<<w<<" root_hits="<<rootHits<<" batch_hits="<<q.hits<<endl;
 assert(w==q.tested+rootHits);
 return 0;
}
