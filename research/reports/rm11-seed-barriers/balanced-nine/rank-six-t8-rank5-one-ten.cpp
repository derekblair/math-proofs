#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <cstdint>
using namespace std;
using Row=array<int,32>;
using U=uint32_t;
void fw(Row& a){for(int b=1;b<32;b*=2)for(int x=0;x<32;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
int main(){
 constexpr U M=2172748159u;
 constexpr U B=1u|2u|4u|16u|256u|65536u;
 set<U> masks;
 auto chi=[](int a,int x){return 1-2*(popcount(unsigned(a&x))&1);};
 for(int x=0;x<32;x++)if(!(B>>x&1))for(int y=x+1;y<32;y++)if(!(B>>y&1))
 for(int s:{1,-1})for(int t:{1,-1}){
  U P=0;
  for(int a=0;a<32;a++){
   int z=0;for(U b=B;b;b&=b-1)z+=chi(a,countr_zero(b));
   z+=s*chi(a,x)+t*chi(a,y);
   if(z%3)P|=1u<<a;
  }
  if(popcount(P)==13)masks.insert(P);
 }
 assert(masks.count(M)&&masks.size()==10);
 array<int,5> perm{0,1,2,3,4};
 set<U> orbit;
 U covered=0;
 do{
  array<int,32> P{};
  for(int a=0;a<32;a++)for(int i=0;i<5;i++)P[a]|=((a>>i)&1)<<perm[i];
  for(int h=0;h<32;h++){
   U Q=0;
   for(U b=M;b;b&=b-1)Q|=1u<<(P[countr_zero(b)]^h);
   orbit.insert(Q);
   if(Q==M)for(int ext:{7,9,11,25,27})covered|=1u<<(P[ext]^h);
  }
 }while(next_permutation(perm.begin(),perm.end()));
 assert(covered==~M);
 for(U q:masks)assert(orbit.count(q));
 for(int ext:{7,9,11,25,27}){
  U E=(1u<<ext);
  assert(!(M&E));
  array<int,14> p{};
  int j=0;for(U b=M|E;b;b&=b-1)p[j++]=countr_zero(b);
  array<set<U>,32> out;
  for(int k=0;k<4782969;k++){
   Row A{};
   int l=k;for(int x:p){A[x]=l%3-1;l/=3;}
   fw(A);
   for(auto& z:A)z=(z+64)%3-1;
   fw(A);
   U X=0;bool ok=true;int i=-1;
   for(U b=~(M|E);b;b&=b-1){
    int x=countr_zero(b),v=abs(A[x]);
    if(v!=0&&v!=6){ok=false;break;}
    if(v==6)X|=1u<<x;
   }
   if(!ok)continue;
   auto v=abs(A[ext]);
   if(v!=2&&v!=4)continue;
   if(v==4)X|=E;
   for(U b=M;b;b&=b-1){
    int x=countr_zero(b),v=abs(A[x]);
    if(v==0||v==2){if(v==2)X|=1u<<x;}
    else if((v==4||v==6)&&i<0){i=x;if(v==6)X|=1u<<x;}
    else {ok=false;break;}
   }
   if(ok&&i>=0)out[i].insert(X);
  }
  int count=0,pair=0;
  for(auto& S:out){count+=S.size();for(U b:S)pair+=S.count(~b);}
  assert(count==0&&pair==0);
  cout<<ext<<" "<<count<<" "<<pair<<endl;
 }
}
