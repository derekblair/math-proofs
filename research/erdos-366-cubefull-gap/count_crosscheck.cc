// This counts the endpoints without enumerating their individual values or doing any filtering.
#define main intersection_scan
#include "scan.cc"
#undef main
int main(int argc,char**argv){
 assert(argc==1||argc==3);
 I L=argc==1?1:parse(argv[1]);
 I N=argc==1?parse("100000000000000000000000000"):parse(argv[2]);
 assert(1<=L&&L<=N);
 assert((L==1||L%8==0)&&N%8==0);
 U B=root(N,4),D=root(N,5);
 std::vector<uint8_t> sf(B+1,1);
 for(U p=2;p*p<=B;p++)for(U n=p*p;n<=B;n+=p*p)sf[n]=0;
 U all=0,even=0,odd_neighbors=0;
 for(U b=1;b<=B;b++)if(sf[b]){
  I x=powi(b,4);
  const U dmax=root(N/x,5);
  for(U d=1;d<=dmax;d++)if(sf[d]&&std::gcd(b,d)==1){
   I c=x*powi(d,5);
   U y=root(N/c,3),z=root((L-1)/c,3);
   if(y<=z)continue;
   all+=y-z;
   even+=(c&1)?y/2-z/2:y-z;
   if(c&1)for(U a:{U(c)&7,(-U(c))&7}){
    auto n=[&](U hi){return hi<a?0:1+(hi-a)/8;};
    odd_neighbors+=n(y)-n(z);
   }
  }
 }
 // The odd endpoint 1 cannot contribute the even endpoint 0.
 if(L==1)--odd_neighbors;
 std::cout<<all<<" "<<even<<" "<<odd_neighbors<<"\n";
 if(argc==1)assert(all==2144335391ULL&&even==1516537298ULL&&odd_neighbors==314133319ULL);
}
