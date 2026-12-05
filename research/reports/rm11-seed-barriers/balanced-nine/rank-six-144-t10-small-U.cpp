#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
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
int main(int argc,char**argv){
 assert(argc==3);int top=atoi(argv[1]),dmax=atoi(argv[2]);
 array<U,64>M{};
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(popcount(unsigned(i&j))&1)M[i]|=1ull<<j;
 for(int k=1;k<=top;k++){
  map<array<int,4>,U>D;U tried=0,tail=0;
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
     if(w&1)return;
     for(int a=1;a<64;a*=2)if(popcount(z&M[a])&1)return;
     tail++;
     array<int,64>a{};
     for(U T=y.pos;T;T&=T-1)a[countr_zero(T)]=1;
     for(U T=y.neg;T;T&=T-1)a[countr_zero(T)]=-1;
     fw(a);
     int A=0,S=0,F=0;
     for(int j:a)switch(abs(j)){case 0:break;case 4:F++;break;case 8:S++;break;
       case 12:A++;break;default:return;}
     assert(S+F==k);
     if(F<=dmax)D[{A,S,F,w}]++;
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
  for(auto [p,n]:D)cout<<p[0]<<","<<p[1]<<","<<p[2]<<","<<p[3]<<" "<<n<<'\n';
 }
}
