#define main general_candidate_main
#include "batch.cc"
#undef main
int main(int argc,char**argv){
 assert(argc==3);
 const bool rev=string(argv[1])=="rev";assert(rev||string(argv[1])=="fwd");
 const V A=stoull(argv[2]);assert(A<=1000000000);
 const U maxN=pw(A,3)+1;
 auto ps=primes(rt(maxN,5));
 mpz_class all=prod(ps,0,ps.size());
 Queue test(all,1<<14);
 const U WM=44100ULL*121*169*289*361*529;
 for(V a=2;a<=A;++a){
  U s=pw(a,3); U n=rev?s+1:s-1;
  V z=n%WM;bool pass=true;
  for(V p:{2,3,5,7,11,13,17,19,23})if(z%p==0&&z%(p*p)){pass=false;break;}
  if(!pass)continue;
  if(smallpower(n))cout<<"DIRECT "<<a<<" "<<out(n)<<endl; else test.add(n,rev);
 }
 test.flush();
 cout<<"DIRECT_TOTAL "<<A-1<<' '<<test.tested<<" other_hits="<<test.hits<<endl;
}
