#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
template<size_t N>void fw(array<int,N>&a){
 for(unsigned d=1;d<N;d*=2)for(unsigned x=0;x<N;x++)if(!(x&d)){
  int u=a[x],v=a[x|d];a[x]=u+v;a[x|d]=u-v;
 }

}
int main(){
 const map<array<int,4>,long long> expected{
  {{12,4,4,32},75},{{13,6,3,36},750},{{10,4,6,28},1080},
  {{11,6,5,32},20162},{{13,8,3,38},5250},{{15,10,1,44},3702}};
 map<array<int,4>,long long> computed;
 for(int k=1;k<=11;k++){
  long long scanned=0;
  map<array<int,4>,long long>M;
  for(int r=0;r<=6&&r<k;r++){
   int n=1<<r;if(n<k)continue;
   vector<int>D;array<int,64>x{};
   for(int z=0;z<n;z++){
    if(popcount(unsigned(z))<=1)x[z]=1;else D.push_back(z);
   }
   auto rec=[&](auto&& self,int j,int d)->void{
    if(!d){
     scanned++;
     array<int,64> y{};
     for(int a=0;a<n;a++)y[a]=x[a];
     fw(y);
     // The spatial transform of a shortened frequency word is tiled period.
     int w=0;for(int& z:y){z=(z+64)%3-1;w+=z!=0;}
     if(w<14||w>64||w%2)return;
     fw(y);
     int A=0,S=0,D=0;
     for(int z:y)switch(abs(z)){case 0:break;case 4:D++;break;
       case 8:S++;break;case 12:A++;break;default:return;}
     assert(D+S==k);
     if(D<=6)M[{A,S,D,w}]++;
     return;
    }
    for(;j<=(int)D.size()-d;j++){
     int q=D[j];x[q]=1;self(self,j+1,d-1);x[q]=-1;self(self,j+1,d-1);x[q]=0;
    }
   };
   rec(rec,0,k-r-1);
  }
  cout<<"k "<<k<<" scanned "<<scanned<<'\n';
  for(auto [p,n]:M)computed[p]+=n;
  for(auto [p,n]:M)cout<<p[0]<<","<<p[1]<<","<<p[2]<<","<<p[3]<<" "<<n<<'\n';
 }
 assert(computed==expected);
}
