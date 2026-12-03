// This counts the endpoints without enumerating their individual values or doing any filtering.
#define main intersection_scan
#include "scan.cc"
#undef main
int main(){
 I N=parse("100000000000000000000000000");
 U B=root(N,4),D=root(N,5);
 std::vector<uint8_t> sf(B+1,1);
 for(U p=2;p*p<=B;p++)for(U n=p*p;n<=B;n+=p*p)sf[n]=0;
 U all=0,even=0,odd_neighbors=0;
 for(U b=1;b<=B;b++)if(sf[b]){
  I x=powi(b,4);
  const U dmax=root(N/x,5);
  for(U d=1;d<=dmax;d++)if(sf[d]&&std::gcd(b,d)==1){
   I c=x*powi(d,5);
   U y=root(N/c,3);
   all+=y;
   even+=(c&1)?y/2:y;
   if(c&1)for(U a:{U(c)&7,(-U(c))&7})if(y>=a)odd_neighbors+=1+(y-a)/8;
  }
 }
 // The odd endpoint 1 cannot contribute the even endpoint 0.
 --odd_neighbors;
 std::cout<<all<<" "<<even<<" "<<odd_neighbors<<"\n";
 assert(all==2144335391ULL&&even==1516537298ULL&&odd_neighbors==314133319ULL);
}
