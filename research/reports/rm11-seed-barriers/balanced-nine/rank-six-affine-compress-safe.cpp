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
  for(int i=1;i<64;i++)if(!(cin>>y[i])){cerr<<"truncated profile\n";return 2;}
  array<U,16>C{};vector<U> sig;
  for(int& i:y){i=(i+14)/2;assert(0<=i&&i<16);}
  for(int i=0;i<64;i++)C[y[i]]|=1ull<<i;
  array<U,2> full{};
  for(int k=0;k<16;k++)full[k/10]|=U(popcount(C[k]))<<(6*(k%10));
  vector<array<U,4>> profiles;
  for(auto a:hyper){
   array<U,2> h{},q{};
   for(int k=0;k<16;k++){
    int p=popcount(C[k]&a);
    h[k/10]|=U(p)<<(6*(k%10));q[k/10]|=U(popcount(C[k])-p)<<(6*(k%10));
   }
   auto l=min(h,q),r=max(h,q);
   profiles.push_back({l[0],l[1],r[0],r[1]});
  }
  sort(profiles.begin(),profiles.end());for(auto a:profiles)for(U n:a)sig.push_back(n);
  sig.push_back(full[0]);sig.push_back(full[1]);
  auto &B=bank[sig];bool already=false;
  for(auto &r:B)if(equiv(r,y)){already=true;break;}
  if(!already){B.push_back({y,order(y)});rep++;}
  n++;
 }

 cerr<<n<<" roots; "<<bank.size()<<" exact signatures and "<<rep<<" affine representatives"<<endl;
 for(auto &[s,B]:bank)for(auto &r:B){for(int v:r.y)cout<<2*v-14<<' ';cout<<'\n';}
}
