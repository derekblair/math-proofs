#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using W=array<int,64>;
using U=uint64_t;
array<U,63> hyper;
struct Rep{W y;W order;};
W order(W y){
 W a{};a[0]=min_element(y.begin(),y.end())-y.begin();
 U seen=1ull<<a[0];
 for(int d=1;d<64;d*=2){
  int b=-1;
  for(int c=1;c<64;c++)if(!(seen>>(a[0]^c)&1)){
   if(b<0){b=c;continue;}
   for(int i=0;i<d;i++)if(y[a[i]^c]!=y[a[i]^b]){
    if(y[a[i]^c]<y[a[i]^b])b=c;
    break;
   }
  }
  for(int i=0;i<d;i++){a[d+i]=a[i]^b;seen|=1ull<<a[d+i];}
 }
 return a;
}
bool equiv(const Rep& r,const W& y){
 array<U,16>C{};for(int i=0;i<64;i++)C[y[i]]|=1ull<<i;
 W image{};
 auto rec=[&](auto&& self,int d,U seen)->bool{
  if(d==64)return true;
  for(U m=C[r.y[r.order[d]]]&~seen;m;m&=m-1){
   int z=countr_zero(m),b=z^image[0];
   bool good=true;
   for(int i=1;i<d;i++)if(y[image[i]^b]!=r.y[r.order[d+i]]){good=false;break;}
   if(!good)continue;
   U add=0;
   for(int i=0;i<d;i++){image[d+i]=image[i]^b;add|=1ull<<image[d+i];}
   if(self(self,2*d,seen|add))return true;
  }
  return false;
 };
 for(U m=C[r.y[r.order[0]]];m;m&=m-1){
  image[0]=countr_zero(m);
  if(rec(rec,1,1ull<<image[0]))return true;
 }
 return false;
}
int main(){
 for(int a=1;a<64;a++)for(int i=0;i<64;i++)if(popcount(unsigned(a&i))%2)hyper[a-1]|=1ull<<i;
 map<vector<U>,vector<Rep>> bank;
 int n=0,rep=0;
 for(W y;cin>>y[0];){
  for(int i=1;i<64;i++)cin>>y[i];
  array<U,10>C{};vector<U> sig;
  for(int& i:y){i=(i+14)/2;assert(0<=i&&i<10);}
  for(int i=0;i<64;i++)C[y[i]]|=1ull<<i;
  U full=0;
  for(int k=0;k<10;k++)full|=U(popcount(C[k]))<<(6*k);
  for(auto a:hyper){
   U h=0,q=0;
   for(int k=0;k<10;k++){
    int p=popcount(C[k]&a);
    h|=U(p)<<(6*k);q|=U(popcount(C[k])-p)<<(6*k);
   }
   sig.push_back(min(h,q));sig.push_back(max(h,q));
  }
  sort(sig.begin(),sig.end());sig.push_back(full);
  auto &B=bank[sig];bool already=false;
  for(auto &r:B)if(equiv(r,y)){already=true;break;}
  if(!already){B.push_back({y,order(y)});rep++;}
  n++;
 }
 assert(n==170660&&bank.size()==5&&rep==5);
 cerr<<n<<" roots; "<<bank.size()<<" exact signatures and "<<rep<<" affine representatives"<<endl;
 for(auto &[s,B]:bank)for(auto &r:B){for(int v:r.y)cout<<2*v-14<<' ';cout<<'\n';}
}
