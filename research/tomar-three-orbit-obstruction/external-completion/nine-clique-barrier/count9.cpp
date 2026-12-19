#include <bit>
#include <array>
#include <vector>
#include <iostream>
#include <string>
#include <cstdint>
using W=__uint128_t;
int n=117;int stack[9];std::array<W,117> adj;std::vector<std::array<int,9>> cliques;
long long nodes=0; 
void rec(W p,int d){
 ++nodes;
 if(std::popcount((uint64_t)p)+std::popcount((uint64_t)(p>>64))<9-d)return;
 if(d==9){
  std::array<int,9>a;for(int i=0;i<9;i++)a[i]=stack[i];cliques.push_back(a);return;
 }
 while(p){
  int i=(uint64_t)p?__builtin_ctzll((uint64_t)p):64+__builtin_ctzll((uint64_t)(p>>64));
  p^=(W(1)<<i);
  stack[d]=i;rec(p&adj[i],d+1);
 }
}
int main() {
 std::string s;for(int i=0;i<n;i++){std::cin>>s;for(int j=0;j<n;j++)if(i!=j&&s[j]=='0')adj[i]|=W(1)<<j;}
 rec((W(1)<<n)-1,0);std::cerr<<nodes<<" nodes, "<<cliques.size()<<" cliques\n";
 std::array<std::array<int,117>,117>D{};for(auto A:cliques)for(int a:A)for(int b:A)D[a][b]++;
 int m=100000,zz=0;
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if((adj[a]>>b)&1){
   int k=D[a][b];m=std::min(m,k);if(k==0){if(zz<5)std::cerr<<"uncovered "<<a<<" "<<b<<"\n";zz++;}
 }
 std::cerr<<"min="<<m<<" zero="<<zz<<"\n";
 for(auto A:cliques){for(int a:A)std::cout<<a<<" ";std::cout<<"\n";}
}
