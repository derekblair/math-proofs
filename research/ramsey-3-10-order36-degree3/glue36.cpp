#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;
const U F=(U(1)<<32)-1;
U M[36];std::vector<U>A[10];
void list(U C,int k,U S,std::vector<U>& V){
 if(!k){V.push_back(S);return;}
 while(std::popcount(C)>=k){U x=C&-C;C^=x;list(C&~M[std::countr_zero(x)],k-1,S|x,V);}
}
bool hits(U X,int v){for(U q:A[v])if(!(X&q))return false;return true;}
bool has(U C,int k){
 if(!k)return true;
 if(std::popcount(C)<k)return false;
 U x=C&-C,C0=C^x;
 return has(C0&~M[std::countr_zero(x)],k-1)||has(C0,k);
}
void decode(std::string const&s){
 assert(s.size()==84&&s[0]=='_');
 std::fill(M,M+36,0);
 for(unsigned i=1,b=0;i<32;i++)for(unsigned j=0;j<i;j++,b++){
  auto d=s[1+b/6]-63;assert(0<=d&&d<64);
  if(d>>(5-b%6)&1)M[i]|=U(1)<<j,M[j]|=U(1)<<i;
 }
 unsigned twice=0;
 for(int i=0;i<32;i++){
  twice+=std::popcount(M[i]);
  for(int j=0;j<32;j++)if(M[i]>>j&1)assert(!(M[i]&M[j]));
 }
 assert(twice==208&&!has(F,9)&&has(F,8));
 for(int k:{2,3,4,7,8}){A[k].clear();list(F,k,0,A[k]);}
}
void rebuild(U a,U b,U c){
 U S[]={a,b,c};
 for(int i=0;i<3;i++){
  M[32+i]=S[i]|(U(1)<<35);
  for(U Y=S[i];Y;Y&=Y-1)M[std::countr_zero(Y)]|=U(1)<<(32+i);
 }
 M[35]=U(7)<<32;
 assert(!has((U(1)<<36)-1,10));
 unsigned twice=0;for(int i=0;i<36;i++){
   twice+=std::popcount(M[i]);for(int j=0;j<36;j++)if(M[i]>>j&1)assert(!(M[i]&M[j]));
 }
 assert(twice==234);
 printf("FOUND rows:");for(U q:M)printf(" %llu",(unsigned long long)q);puts("");
}
bool test(int a,int b,int c,size_t* counts){
 for(U x:A[a])for(U y:A[b]){
  if(a==b&&x>=y)continue;
  if(x&y)continue;
  ++counts[0];
  if(!hits(x|y,8))continue;
  ++counts[1];
  for(U z:A[c]){
   if(b==c&&y>=z)continue;
   if((x|y)&z)continue;
   ++counts[2];
   if(!hits(x|z,8)||!hits(y|z,8))continue;
   ++counts[3];
   if(!hits(x|y|z,7))continue;
   rebuild(x,y,z);return true;
  }
 }
 return false;
}
int main(){
 std::string s;unsigned n=0;size_t c1[4]{},c2[4]{};
 while(std::cin>>s){
  ++n;decode(s);
  if(test(3,3,4,c1)||test(2,4,4,c2)){printf("candidate from published seed %u\n",n);return 1;}
 }
 assert(n==39);
 for(auto P:{c1,c2}){
  printf("base pairs %zu first-pass %zu triples %zu all pair tests pass %zu\n",P[0],P[1],P[2],P[3]);
 }
 puts("No degree-3 36-vertex graph with e=117.");
}
