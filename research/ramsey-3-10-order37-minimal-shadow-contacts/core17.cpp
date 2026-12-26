#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <set>
#include <string>
#include <vector>
using U=uint64_t;
using C=std::array<U,17>;
const U F=(U(1)<<32)-1;
U A[32],B[17];size_t vis=0;std::set<U> witness;
void scan(unsigned left,U used,C const& candidate){
 ++vis;
 if(!left){witness.insert(used);return;}
 int j=-1,best=33;
 for(unsigned D=left;D;D&=D-1){
  int t=std::countr_zero(D),p=std::popcount(candidate[t]);
  if(!p)return;
  if(p<best){best=p;j=t;}
 }
 unsigned next=left^(1u<<j);
 for(U R=candidate[j];R;R&=R-1){
  int q=std::countr_zero(R);U r=U(1)<<q;
  C Z=candidate;bool okay=true;
  for(unsigned D=next;D;D&=D-1){
   int t=std::countr_zero(D);Z[t]&=((B[j]>>t&1)?A[q]:(F&~A[q]))&~r;
   if(!Z[t]){okay=false;break;}
  }
  if(okay)scan(next,used|r,Z);
 }
}
void decode(std::string const& s,int n,U* p){
 assert(s[0]-63==n&&int(s.size())==1+(n*(n-1)/2+5)/6);std::fill(p,p+n,0);
 int k=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)
   if((s[1+k/6]-63)>>(5-k%6)&1)p[i]|=U(1)<<j,p[j]|=U(1)<<i;
}
bool iset(U const*p,U left,int k){
 if(!k)return true;
 while(std::popcount(left)>=k){U b=left&-left;left^=b;if(iset(p,left&~p[std::countr_zero(b)],k-1))return true;}
 return false;
}
int main(){
 std::ifstream seeds("r39-32-e104.g6"),patterns("r36-17.g6");
 std::vector<std::string> T;std::string s;while(patterns>>s)T.push_back(s);assert(T.size()==7);
 size_t n=0,found=0;
 while(seeds>>s){
  ++n;decode(s,32,A);witness.clear();
  for(auto const&t:T){
   decode(t,17,B);assert(!iset(B,(U(1)<<17)-1,6)&&iset(B,(U(1)<<17)-1,5));
   C Z{};for(int i=0;i<17;i++)for(int j=0;j<32;j++)if(std::popcount(A[j])>=std::popcount(B[i]))Z[i]|=U(1)<<j;
   scan((1u<<17)-1,0,Z);
  }
  for(U w:witness){assert(!iset(A,w,6));printf("sub %zu %llu\n",n,(unsigned long long)w);}
  found+=witness.size();
  printf("seed %zu subgraphs %zu search nodes %zu\n",n,witness.size(),vis);fflush(stdout);
 }
 assert(n==39);printf("total %zu\n",found);
}
