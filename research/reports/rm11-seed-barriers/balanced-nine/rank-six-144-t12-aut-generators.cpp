#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
#include <unordered_set>
using namespace std;
using W=array<int,64>;
using U=uint64_t;
array<U,63> hyper;
struct Rep{W y;W order;};
W order(W y){
 W a{};array<int,16> freq{};
 for(int u:y)freq[u]++;
 for(int j=1;j<64;j++)if(pair{freq[y[j]],y[j]}<pair{freq[y[a[0]]],y[a[0]]})a[0]=j;
 U seen=1ull<<a[0];
 for(int d=1;d<64;d*=2){
  int b=-1;
  for(int c=1;c<64;c++)if(!(seen>>(a[0]^c)&1)){
   if(b<0){b=c;continue;}
   for(int i=0;i<d;i++)if(y[a[i]^c]!=y[a[i]^b]){
    if(pair{freq[y[a[i]^c]],y[a[i]^c]}<pair{freq[y[a[i]^b]],y[a[i]^b]})b=c;
    break;
   }
  }
  for(int i=0;i<d;i++){a[d+i]=a[i]^b;seen|=1ull<<a[d+i];}
 }
 return a;
}
U encode(const W& g){
 U out=g[0];
 for(int j=0;j<6;j++)out|=U(g[1<<j]^g[0])<<(6*(j+1));
 return out;
}
int ev(U f,int x){
 int out=f&63;
 for(unsigned u=x;u;u&=u-1)out^=(f>>(6*(countr_zero(u)+1)))&63;
 return out;
}
U multiply(U f,U g){
 int x=ev(f,g&63);
 U ans=x;
 for(int j=1;j<=6;j++)ans|=U(ev(f,(g&63)^((g>>(6*j))&63))^x)<<(6*j);
 return ans;
}
struct Closure{
 unordered_set<U> S;
 vector<U> queue,gens;
 Closure(){
  W id{};for(int i=0;i<64;i++)id[i]=i;
  queue.push_back(encode(id));S.insert(queue[0]);
 }
 void include(const W& g){
  U v=encode(g);
  if(S.count(v))return;
  gens.push_back(v);
  for(size_t i=0,n=queue.size();i<queue.size();i++){
   U x=queue[i];
   if(i<n){
    U y=multiply(v,x);if(S.insert(y).second)queue.push_back(y);
   }else{
    for(U z:gens){
     U y=multiply(z,x);if(S.insert(y).second)queue.push_back(y);
    }
   }
  }
  assert(S.count(v));
 }
};
void automorphisms(W y){
 W order0=order(y),image{};
 array<U,16>C{};for(int i=0;i<64;i++)C[y[i]]|=1ull<<i;
 Closure group;U count=0;
 auto rec=[&](auto&& self,int d,U seen)->void{
  if(d==64){
   W g{};
   for(int i=0;i<64;i++)g[order0[i]]=image[i];
   assert(g[0]<64);
   group.include(g);count++;return;
  }
  for(U m=C[y[order0[d]]]&~seen;m;m&=m-1){
   int z=countr_zero(m),b=z^image[0];
   bool good=true;
   for(int i=1;i<d;i++)if(y[image[i]^b]!=y[order0[d+i]]){good=false;break;}
   if(!good)continue;
   U add=0;
   for(int i=0;i<d;i++){image[d+i]=image[i]^b;add|=1ull<<image[d+i];}
   self(self,2*d,seen|add);
  }
 };
 for(U m=C[y[order0[0]]];m;m&=m-1){
  image[0]=countr_zero(m);rec(rec,1,1ull<<image[0]);
 }

 assert(group.S.size()==count);
 cout<<count<<' '<<group.gens.size()<<'\n';
 for(U z:group.gens){
  for(int x=0;x<64;x++)cout<<ev(z,x)<<' ';
  cout<<'\n';
 }
}
int main(){
 W y;for(int& x:y){assert(cin>>x);assert(-14<=x&&x<=10&&x%2==0);x=(x+14)/2;}
 automorphisms(y);
}
