#include <array>
#include <bit>
#include <algorithm>
#include <vector>
#include <map>
#include <iostream>
#include <cstdint>
const int K=12;
std::map<std::vector<int>,uint64_t> good;
int w[K],U[1<<K];
bool dy(int v){return v==8||v==16||v==32;}
void walk(int i){
 if(i==K){
  for(int j=0;j<K;j++){int len=2;for(int c=0;c<K-1;c++){len+=w[(j+c)%K]-2;if(dy(len))return;if(len>32)break;}}
  constexpr unsigned all=(1u<<K)-1;
  for(unsigned m=1;m<=all;m++){
   U[m]=U[m&(m-1)]+w[std::countr_zero(m)]-2;
   unsigned rot=((m<<1)|(m>>(K-1)))&all;
   if(dy(K+U[m]-2*std::popcount(m&rot)))return;
  }
  std::vector<int> a(w,w+K);std::sort(a.begin(),a.end());good[a]++;return;
 }
 for(int a:{5,7,9,10,11,12}){ // the missing 6 would already give K+6-2=16
   w[i]=a;bool stop=false;int x=2;
   for(int t=i;t>=0&&i-t+1<K;t--){x+=w[t]-2;if(dy(x)){stop=true;break;}if(x>32)break;}
   if(stop)continue;
   for(int j=0;j<i;j++) if(dy(K+a+w[j]-4-2*(i-j==1 || (i==K-1&&j==0)))) {stop=true;break;}
   if(!stop)walk(i+1);
 }
}
int main(){
 walk(0);uint64_t n=0;for(auto &[k,c]:good)n+=c;
 std::cout<<K<<" centered "<<13841287201ull<<" surviving "<<n<<", "<<good.size()<<" multisets\n";
 for(auto &[r,c]:good){for(int z:r)std::cout<<z<<" ";std::cout<<": "<<c<<"\n";}
}
