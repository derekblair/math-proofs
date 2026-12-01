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
bool okay(U Z,U A,U B,U C,U D){U Q[]={A,B,C,D};
unsigned add=0,force=0;int e=0;
for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,e++){
 if(!(Q[i]&Q[j]))add|=1u<<e;
 if(!hit(10,Z,Q[i]|Q[j]))force|=1u<<e;
}
if(force&~add)return false;
for(unsigned m=add;;m=(m-1)&add){
 if((m&force)==force&&((m&11)!=11)&&((m&21)!=21)&&((m&38)!=38)&&((m&56)!=56)&&
 ((m&11)||hit(9,Z,A|B|C))&&((m&21)||hit(9,Z,A|B|D))&&
 ((m&38)||hit(9,Z,A|C|D))&&((m&56)||hit(9,Z,B|C|D))&&
 (m||hit(8,Z,A|B|C|D)))return true;
 if(!m)break;
}
return false;}
int main(){for(auto &x:a){unsigned long long p;assert(scanf("%llu",&p)==1);x=p;}
for(int k=8;k<=12;k++)sets(full,k,0,k);
fprintf(stderr,"exact independent sets 8–12: %zu %zu %zu %zu %zu\n",S[8].size(),S[9].size(),S[10].size(),S[11].size(),S[12].size());assert(S[12].empty());
size_t triples=0,nn=0;for(int i=0;i<52;i++)for(int j=i+1;j<52;j++)for(int l=j+1;l<52;l++){
U Z=(U(1)<<i)|(U(1)<<j)|(U(1)<<l);std::vector<U> R;for(U q:S[11])if(!(q&Z))R.push_back(q);N.clear();gen(full^Z,0,R);nn+=N.size();
for(size_t x=0;x<N.size();x++)for(size_t y=x;y<N.size();y++){
if((N[x]&N[y])&&!hit(10,Z,N[x]|N[y]))continue;
for(size_t z=y;z<N.size();z++){
if((N[x]&N[z])&&!hit(10,Z,N[x]|N[z]))continue;
if((N[y]&N[z])&&!hit(10,Z,N[y]|N[z]))continue;
for(size_t w=z;w<N.size();w++){++triples;if(okay(Z,N[x],N[y],N[z],N[w])){printf("FOUND %d %d %d %llu %llu %llu %llu\n",i,j,l,(unsigned long long)N[x],(unsigned long long)N[y],(unsigned long long)N[z],(unsigned long long)N[w]);return 0;}}}
}
}printf("NO, neighborhoods total %zu; candidate triples after initial pair bound %zu\n",nn,triples);}
