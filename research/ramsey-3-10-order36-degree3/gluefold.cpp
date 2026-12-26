#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using U=unsigned long long;
const U F=(U(1)<<32)-1;
U a[36];std::vector<U> is[10];
void sets(U left,int k,U s,std::vector<U>& result){
 if(!k){result.push_back(s);return;}
 while(std::popcount(left)>=k){U b=left&-left;left^=b;sets(left&~a[std::countr_zero(b)],k-1,s|b,result);}
}
void hit(U left,int k,U s,std::vector<U> const& R,std::vector<U>& out){
 if(std::popcount(left)<k)return;
 if(R.empty()){sets(left,k,s,out);return;}
 if(!k)return;
 int count=33;U piv=0;
 for(U q:R){
  U t=q&left;int x=std::popcount(t);
  if(!x)return;
  if(x<count){piv=t;count=x;}
 }
 // Each valid output chooses a first vertex of the selected unresolved set.
 while(piv){
  U bit=piv&-piv;piv^=bit;left^=bit;
  std::vector<U> H;H.reserve(R.size());
  for(U q:R)if(!(q&bit))H.push_back(q);
  hit(left&~a[std::countr_zero(bit)],k-1,s|bit,H,out);
 }
}
void dec(std::string const&s){
 assert(s.size()==84&&s[0]=='_');std::fill(a,a+36,0);
 int pos=0,twice=0;
 for(int v=0;v<32;v++)for(int u=0;u<v;u++,pos++){
  if((s[1+pos/6]-63)>>(5-pos%6)&1)a[v]|=U(1)<<u,a[u]|=U(1)<<v;
 }
 for(int i=0;i<32;i++){twice+=std::popcount(a[i]);for(int j=0;j<i;j++)if(a[i]>>j&1)assert(!(a[i]&a[j]));}
 assert(twice==208);
 for(int k:{2,3,7,8,9}){is[k].clear();sets(F,k,0,is[k]);}
 assert(is[9].empty()&&!is[8].empty());
}
bool test(int x,int y,int z,size_t& paired,size_t& accepted){
 for(U A:is[x]){
  std::vector<U> constraints,Bs;
  for(U q:is[8])if(!(q&A))constraints.push_back(q);
  hit(F^A,y,0,constraints,Bs);
  for(U B:Bs){
   if(x==y&&A>=B)continue;
   ++paired;
   std::vector<U> K,Cs;
   for(U q:is[8])if(!(q&A)||!(q&B))K.push_back(q);
   for(U q:is[7])if(!(q&(A|B)))K.push_back(q);
   hit(F^(A|B),z,0,K,Cs);
   for(U C:Cs)if(y!=z||B<C){
    ++accepted;printf("FOUND %llu %llu %llu\n",A,B,C);return true;
   }
  }
 }
 return false;
}
int main(){
 size_t n=0,p[2]{},w[2]{};
 std::string s;
 while(std::cin>>s){
  ++n;dec(s);
  if(test(3,3,4,p[0],w[0])||test(2,4,4,p[1],w[1])){printf("candidate seed %zu\n",n);return 1;}
 }
 assert(n==39);
 printf("hit-first pairs %zu %zu; accepted %zu %zu\n",p[0],p[1],w[0],w[1]);
}
