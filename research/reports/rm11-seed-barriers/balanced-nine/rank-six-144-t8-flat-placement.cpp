#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
struct F{U pos,neg;};
F addchar(F a,U m){U z=~(a.pos|a.neg);return {(z&~m)|(a.neg&m),(a.pos&~m)|(z&m)};}
void fw(array<int,64>&a){
 for(int d=1;d<64;d*=2)for(int j=0;j<64;j++)if(!(j&d)){
  int x=a[j],y=a[j|d];a[j]=x+y;a[j|d]=x-y;
 }
}
struct Flat{U M;array<U,14> half;};
array<unsigned,64> mono{};
vector<Flat> flats;
int dot(unsigned x,unsigned y){return popcount(x&y)&1;}
void init_flats(){
 for(int x=0;x<64;x++){
  mono[x]=1u;
  for(int i=0;i<6;i++)if(x>>i&1)mono[x]|=1u<<(i+1);
  int j=7;
  for(int b=0;b<6;b++)for(int a=0;a<b;a++,j++)if((x>>a&1)&&(x>>b&1))mono[x]|=1u<<j;
 }
 set<U> LS,ALL;
 for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){
  array<int,8>L{0,a,b,a^b,c,a^c,b^c,a^b^c};
  U z=0;for(int x:L)z|=1ull<<x;
  if(popcount(z)!=8||!LS.insert(z).second)continue;
  for(int v=0;v<64;v++){
   U M=0;for(int x:L)M|=1ull<<(x^v);
   if(!ALL.insert(M).second)continue;
   Flat F{M,{}};int k=0;
   for(int b=1;b<8;b++)for(int p=0;p<2;p++){
    U A=0;for(int i=0;i<8;i++)if(dot(b,i)==p)A|=1ull<<(L[i]^v);
    F.half[k++]=A;
   }
   flats.push_back(F);
  }
 }
 assert(LS.size()==1395&&flats.size()==11160);
}
bool elliptic(unsigned code){
 // Any quadratic with 36 ones in six variables is nondegenerate elliptic.
 int a=0;for(unsigned m:mono)a+=dot(code,m);
 return a==36;
}
bool feasible(U pos,U neg){
 assert(!(pos&neg));
 array<unsigned,22>E{};
 for(U S=pos|neg;S;S&=S-1){
  int x=countr_zero(S);
  unsigned a=mono[x]|(((pos>>x)&1)<<22);
  while(a&((1u<<22)-1)){
   int i=countr_zero(a);
   if(E[i])a^=E[i];else {E[i]=a;break;}
  }
  if(a==(1u<<22))return false;
 }
 auto search=[&](auto&& self,int i,unsigned c)->bool{
  if(i<0)return elliptic(c);
  if(E[i]){
   int bit=dot(c|(1u<<22),E[i]);
   return self(self,i-1,c|(unsigned(bit)<<i));
  }
  return self(self,i-1,c)||self(self,i-1,c|(1u<<i));
 };
 return search(search,21,0);
}
unsigned placement_mask(U A,U S,U D){
 unsigned found=0;
 for(const auto& F:flats){
  if(F.M&(A|S))continue;
  U d=F.M&D;int n=popcount(d);
  if(n<3||n>4||popcount(D)-n>2)continue;
  for(U H:F.half){
   if((H&d)!=d)continue;
   if(feasible(A|H,S|(D&~F.M)|(F.M^H))){found|=1u<<n;break;}
  }
  if(found==24)return found;
 }
 return found;
}
int main(int argc,char**argv){
 assert(argc==3);init_flats();int top=atoi(argv[1]),dmax=atoi(argv[2]);
 array<U,64>M{};
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(popcount(unsigned(i&j))&1)M[i]|=1ull<<j;
 for(int k=1;k<=top;k++){
  map<array<int,5>,U>D;U tried=0,tail=0;
  for(int r=0;r<=6&&r<k;r++){
   int n=1<<r;
   if(n<k)continue;
   F init{};vector<int>E;
   for(int x=0;x<n;x++)if(popcount(unsigned(x))<=1)init=addchar(init,M[x]);else E.push_back(x);
   auto rec=[&](auto&& self,int j,int d,F y)->void{
    if(!d){
     ++tried;
     U z=y.pos|y.neg;
     int w=popcount(z);
     if(w<14||w>48||w%2)return;
     for(int a=1;a<64;a*=2)if(popcount(z&M[a])&1)return;
     tail++;
     array<int,64>a{};
     for(U T=y.pos;T;T&=T-1)a[countr_zero(T)]=1;
     for(U T=y.neg;T;T&=T-1)a[countr_zero(T)]=-1;
     fw(a);
     int A=0,S=0,F=0;U as=0,ss=0,fs=0;
     for(int i=0;i<64;i++)switch(abs(a[i])){
       case 0:break;case 4:F++;fs|=1ull<<i;break;case 8:S++;ss|=1ull<<i;break;
       case 12:A++;as|=1ull<<i;break;default:return;}
     assert(S+F==k);
     if(3<=F&&F<=dmax){
      unsigned p=placement_mask(as,ss,fs);
      if(p)D[{A,S,F,w,int(p)}]++;
     }
     return;
    }
    for(;j<=(int)E.size()-d;j++){
     int x=E[j];
     self(self,j+1,d-1,addchar(y,M[x]));
     self(self,j+1,d-1,addchar(y,~M[x]));
    }
   };
   rec(rec,0,k-r-1,init);
  }
  cout<<"k "<<k<<": "<<tried<<" tried "<<tail<<" Fourier replays\n";
  for(auto [p,n]:D)cout<<p[0]<<","<<p[1]<<","<<p[2]<<","<<p[3]<<","<<p[4]<<" "<<n<<'\n';
 }
}
