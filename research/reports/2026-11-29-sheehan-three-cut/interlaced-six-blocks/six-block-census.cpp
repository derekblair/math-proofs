#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;using W=vector<U>;using V=vector<int>;
void put(W& E,int x,int y){E[x]|=1ull<<y;E[y]|=1ull<<x;}
struct Fixture{
 int n=0,u,v;
 array<array<V,2>,2>A; // color 0 or 1, first/second cyclic blocks
 array<int,2> wide;
 W R;
 Fixture(int m,int k,int b0,int b1):wide{b0,b1}{
  for(int b=0;b<6;b++){
   if(b==1||b==4){n++;continue;}
   int c=(b%3==0)?0:1,t=b/3,w=(c==0?m:k)+(t==wide[c]);
   for(int j=0;j<w;j++)A[c][t].push_back(n++);
  }
  R.resize(n);
  for(int i=0;i<n;i++)put(R,i,(i+1)%n);
  u=A[0][wide[0]].back();v=(u+1)%n;
  for(int c=0;c<2;c++)A[c][wide[c]].pop_back();
  assert(n<63);
 }
 void add(W& E,int c,const V&p)const{
  auto const &L=A[c][0],&Q=A[c][1];
  assert(L.size()==Q.size()&&p.size()==L.size());
  for(int i=0;i<(int)p.size();i++)put(E,L[i],Q[p[i]]);
 }
 bool alt(W E)const{
  auto f=[&](auto&&self,int a,U r)->int{
   if(!r)return (E[a]>>u)&1u;
   int h=0;for(U x=r&E[a];x;x&=x-1){
    const int z=countr_zero(x);
    h+=self(self,z,r^(1ull<<z));if(h>=2)return 2;
   }
   return h;
  };
  return f(f,v,((1ull<<n)-1)^(1ull<<u)^(1ull<<v))>=2;
 }
 vector<V> bad(int c)const{
  V p(A[c][0].size());iota(p.begin(),p.end(),0);vector<V>L;
  do{W E=R;add(E,c,p);if(!alt(E))L.push_back(p);}while(next_permutation(p.begin(),p.end()));
  return L;
 }
};
int main(int argc,char**argv){
 int last=argc>1?stoi(argv[1]):6;
 for(int m=2;m<=last;m++)for(int k=2;k<=last;k++){
  for(int j=0;j<2;j++)for(int l=0;l<2;l++){
   Fixture F(m,k,j,l);auto B=F.bad(0),C=F.bad(1);
   uint64_t no=0;
   for(auto const&p:B)for(auto const&q:C){
    W E=F.R;F.add(E,0,p);F.add(E,1,q);
    if(!F.alt(E)){
     no++;
     if(no==1){cout<<" first failing permutations";for(int x:p)cout<<" "<<x;cout<<" |";for(int x:q)cout<<" "<<x;cout<<endl;}
    }
   }
   cout<<"m "<<m<<" k "<<k<<" wide "<<j<<" "<<l<<" single unique "<<B.size()<<" "<<C.size()<<" joint unique "<<no<<endl;
  }
 }
}
