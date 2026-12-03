// Exact rational LLL support for the mixed finite-search reference.
// Input: dimension, integer scale, then the rows of a full-rank integer basis.
// Output: the integer coefficients of its first reduced row.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=mpz_class;
using Q=mpq_class;
int main(){
 int n;I scale;if(!(std::cin>>n>>scale)||n<1||n>256||scale<1)throw std::runtime_error("dimension or scale");
 std::vector<std::vector<I>> b(n,std::vector<I>(n)),u=b;
 for(auto &v:b)for(auto &x:v)if(!(std::cin>>x))throw std::runtime_error("basis");
 for(int i=0;i<n;++i)u[i][i]=1;
 auto emit=[&](int i){for(int j=0;j<n;++j)std::cout<<u[i][j]<<(j+1==n?'\n':' ');};
 auto short_row=[&](int i){I a=0;for(const auto&x:b[i])a+=abs(x);return a<scale;};
 for(int i=0;i<n;++i)if(short_row(i)){emit(i);return 0;}
 std::vector<std::vector<Q>> mu(n,std::vector<Q>(n)),w=mu;
 std::vector<Q> norm(n);
 for(int i=0;i<n;++i){
  for(int z=0;z<n;++z)w[i][z]=b[i][z];
  for(int j=0;j<i;++j){
   Q a=0;for(int z=0;z<n;++z)a+=w[i][z]*w[j][z];
   mu[i][j]=a/norm[j];
   for(int z=0;z<n;++z)w[i][z]-=mu[i][j]*w[j][z];
  }
  for(int z=0;z<n;++z)norm[i]+=w[i][z]*w[i][z];
  if(norm[i]==0)throw std::runtime_error("singular");
 }
 for(int k=1;k<n;){
  for(int i=k-1;i>=0;--i){
   const Q near=mu[k][i]+Q(1,2);
   I a;mpz_fdiv_q(a.get_mpz_t(),near.get_num_mpz_t(),near.get_den_mpz_t());
   if(!a)continue;
   for(int z=0;z<n;++z){
    b[k][z]-=a*b[i][z];
    u[k][z]-=a*u[i][z];
   }
   for(int j=0;j<i;++j)mu[k][j]-=a*mu[i][j];
   mu[k][i]-=a;
  }
  if(short_row(k)){emit(k);return 0;}
  const Q t=mu[k][k-1];
  if(norm[k]>=(Q(3,4)-t*t)*norm[k-1]){++k;continue;}
  const Q v=norm[k]+t*t*norm[k-1], ratio=norm[k-1]/v;
  norm[k]*=ratio;norm[k-1]=v;
  mu[k][k-1]=t*ratio;
  for(int i=0;i<k-1;++i)std::swap(mu[k][i],mu[k-1][i]);
  for(int i=k+1;i<n;++i){
   const Q prev=mu[i][k];
   mu[i][k]=mu[i][k-1]-t*prev;
   mu[i][k-1]=prev+mu[k][k-1]*mu[i][k];
  }
  std::swap(b[k],b[k-1]);std::swap(u[k],u[k-1]);
  if(k>1)--k;
 }
 for(int i=0;i<n;++i){
  for(int j=0;j<i;++j)if(abs(mu[i][j])>Q(1,2))throw std::runtime_error("size reduction");
  if(i&&norm[i]<(Q(3,4)-mu[i][i-1]*mu[i][i-1])*norm[i-1])
   throw std::runtime_error("Lovasz condition");
 }
 emit(0);
}
