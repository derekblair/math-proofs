#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using U=uint64_t;
U a[52]; const U full=(U(1)<<52)-1;
std::vector<U> S[13],N;
void sets(U P,int k,U A,int K){if(!k){S[K].push_back(A);return;}while(std::popcount(P)>=k){U x=P&-P;P^=x;sets(P&~a[std::countr_zero(x)],k-1,A|x,K);}}
void comp(U P,U A){N.push_back(A);while(P){U x=P&-P;P^=x;comp(P&~a[std::countr_zero(x)],A|x);}}
void gen(U P,U A,std::vector<U>const&R){if(R.empty()){comp(P,A);return;}U B=P;int c=53;for(U q:R){U C=q&P;int h=std::popcount(C);if(h<c){B=C;c=h;if(!h)return;}}
while(B){U x=B&-B;B^=x;P^=x;std::vector<U> T;T.reserve(R.size());for(U q:R)if(!(q&x))T.push_back(q);gen(P&~a[std::countr_zero(x)],A|x,T);}}
bool hit(int k,U V,U X){for(U q:S[k])if(!(q&(V|X)))return false;return true;}
bool okay(U Z,U A,U B,U C){U Q[]={A,B,C};for(int m=0;m<7;m++){bool good=true;for(int j=0;j<3;j++){int k=(j+1)%3;
if((m>>j&1)?(Q[j]&Q[k])!=0:!hit(10,Z,Q[j]|Q[k])){good=false;break;}}
if(good&&(m||hit(9,Z,A|B|C)))return true;}return false;}
int main(){for(auto &x:a){unsigned long long p;assert(scanf("%llu",&p)==1);x=p;}
for(int k=9;k<=12;k++)sets(full,k,0,k);
fprintf(stderr,"exact independent sets 9–12: %zu %zu %zu %zu\n",S[9].size(),S[10].size(),S[11].size(),S[12].size());assert(S[12].empty());
size_t triples=0,nn=0;for(int i=0;i<52;i++)for(int j=i+1;j<52;j++){
U Z=(U(1)<<i)|(U(1)<<j);std::vector<U> R;for(U q:S[11])if(!(q&Z))R.push_back(q);N.clear();gen(full^Z,0,R);nn+=N.size();
for(size_t x=0;x<N.size();x++)for(size_t y=x;y<N.size();y++){
if((N[x]&N[y])&&!hit(10,Z,N[x]|N[y]))continue;
for(size_t z=y;z<N.size();z++){++triples;if(okay(Z,N[x],N[y],N[z])){printf("FOUND %d %d %llu %llu %llu\n",i,j,(unsigned long long)N[x],(unsigned long long)N[y],(unsigned long long)N[z]);return 0;}}}
}printf("NO, neighborhoods total %zu; candidate triples after initial pair bound %zu\n",nn,triples);return 0;}
