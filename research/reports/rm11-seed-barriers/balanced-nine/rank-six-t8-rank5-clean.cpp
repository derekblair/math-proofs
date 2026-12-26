#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <set>
#include <map>
#include <vector>
#include <cstdint>
using namespace std;
using Row=array<int,32>;
using U=uint32_t;
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))&1);}
void fw(Row& a){for(int b=1;b<32;b*=2)for(int x=0;x<32;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
int main(){
 constexpr U B=1u|2u|4u|16u|256u|65536u;
 set<U> masks;
 int forms=0;
 for(int x=0;x<32;x++)if(!(B>>x&1))for(int y=x+1;y<32;y++)if(!(B>>y&1))
 for(int s:{1,-1})for(int t:{1,-1}){
  U M=0;bool flat=true;
  for(int a=0;a<32;a++){
   int z=0;for(U b=B;b;b&=b-1)z+=chi(a,countr_zero(b));
   z+=s*chi(a,x)+t*chi(a,y);
   if(z%3)M|=1u<<a;else if(z)flat=false;
  }
  if(popcount(M)==13){assert(flat);masks.insert(M);forms++;}
 }
 assert(forms==10&&masks.size()==10);
 uint64_t trials=0;
 for(U M:masks){
  map<U,set<array<uint8_t,13>>> out;
  array<int,13> p{};
  int j=0;for(U b=M;b;b&=b-1)p[j++]=countr_zero(b);
  int admissible=0;
  for(int k=0;k<1594323;k++){ // 3^13
   Row A{};
   int l=k;for(int x:p){A[x]=l%3-1;l/=3;}
   fw(A);
   for(auto& z:A)z=(z+64)%3-1;
   fw(A);++trials;
   U X=0;bool ok=true;
   for(U b=~M;b;b&=b-1){
    int x=countr_zero(b),v=abs(A[x]);
    if(v!=0&&v!=6){ok=false;break;}
    if(v==6)X|=1u<<x;
   }
   array<uint8_t,13> T{};
   for(int j=0;j<13&&ok;j++){
    int K=abs(A[p[j]]);
    if(K>10||(K%2))ok=false;
    else T[j]=K;
   }
   if(ok){out[X].insert(T);++admissible;}
  }
  long long covers=0,exact=0; set<pair<int,int>> energies;
  for(auto&[X,L]:out)if(auto i=out.find((~M)^X);i!=out.end()){
   covers++;
   for(auto a:L)for(auto b:i->second){
    bool ok=true;
    for(int j=0;j<13;j++){
     int h=a[j]+b[j];
     if(h>10||h%4!=2){ok=false;break;}
    }
    exact+=ok; if(ok){int f=0,g=0;for(int j=0;j<13;j++){for(int W:{int(a[j])+int(b[j]),abs(int(a[j])-int(b[j]))}){f+=W==6;g+=W==10;}} if((f+3*g)%4==2&&f<=2)energies.insert({f,g});}
   }
  }
  cout<<M<<" "<<admissible<<" "<<out.size()<<" "<<covers<<" "<<exact<<"\n";
  assert(energies== (set<pair<int,int>>{{0,14},{1,15},{2,8},{2,12},{2,16},{2,24}}));
 }
 cout<<"masks "<<masks.size()<<" trials "<<trials<<"\n";
}
