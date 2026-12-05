#include <bit>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <set>
using U=std::uint64_t;
int n,r,goal,dmax;
U full, rows[64],sym[32];
std::set<U> survivors;
U rot(U S,int z){return z?((S<<z)|(S>>(n-z)))&full:S;}
bool triangle(U A){
 for(U S=A;S;S&=S-1)if(A&rot(A,std::countr_zero(S)))return true;
 return false;
}
bool indep(U P,int k){
 if(k<=0)return true;
 if(std::popcount(P)<k)return false;
 const int v=std::countr_zero(P);
 const U Q=P^(U(1)<<v);
 return indep(Q&~rows[v],k-1)||indep(Q,k);
}
void visit(int first,U A,int degree){
 bool maximal=true;
 for(int i=1;i<=n/2;i++)if(!(A&sym[i])&&!triangle(A|sym[i])){maximal=false;break;}
 if(maximal){
  for(int i=0;i<n;i++)rows[i]=rot(A,i);
  if(!indep(full&~(A|1),goal-1)){
   U ans=~U(0);
   for(int u=1;u<n;u++)if(std::gcd(u,n)==1){
    U bits=0;
    for(int x=1;x<=n/2;x++)if(A&sym[x]){
     int j=(x*u)%n;
     bits|=U(1)<<std::min(j,n-j);
    }
    ans=std::min(ans,bits);
   }
   survivors.insert(ans);
  }
 }
 for(int i=first;i<=n/2;i++){
  int d=degree+std::popcount(sym[i]);
  if(d<=dmax&&!triangle(A|sym[i]))visit(i+1,A|sym[i],d);
 }
}
int main(){
 for(n=53;n<=63;n++){
  r=n-53;full=(U(1)<<n)-1;
  for(int i=1;i<=n/2;i++)sym[i]=(U(1)<<i)|(U(1)<<(n-i));
  dmax=(11*(n-r))/(n-2*r);
  goal=1+(11*n)/(n-r);
  survivors.clear();visit(1,0,0);
  for(U x:survivors)printf("mask %llu\n",(unsigned long long)x);
  printf("literal n=%d dmax=%d goal=%d representatives=%zu\n",n,dmax,goal,survivors.size());
 }
}
