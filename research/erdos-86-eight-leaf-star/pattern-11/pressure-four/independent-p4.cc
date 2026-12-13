#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=__uint128_t;
int pop(I a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
int dst(int a,int b){return popcount(unsigned(a^b));}
int pick(I a){return uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64));}
uint64_t cnt(I a,int k,const vector<I>& ok){
 if(k<0)return 0;
 if(k==0)return 1;
 uint64_t n=0;
 while(pop(a)>=k){int j=pick(a);a^=I(1)<<j;n+=cnt(a&ok[j],k-1,ok);}
 return n;
}
int main(){
 int i,j,n;
 while(cin>>i>>j>>n){
  vector<int>S(n);for(int& x:S)cin>>x;
  vector<int>v;
  for(int x=0;x<256;x++)if(popcount(unsigned(x))>=4&&!(popcount(unsigned(x))&1)){
   if(all_of(S.begin(),S.end(),[&](int y){return dst(x,y)>=4;}))v.push_back(x);
  }
  vector<I> ok(v.size());
  for(int a=0;a<int(v.size());a++)for(int b=0;b<int(v.size());b++)
     if(dst(v[a],v[b])>=4)ok[a]|=I(1)<<b;
  uint64_t count=0;
  for(int a=0;a<int(v.size());a++)for(int b=a+1;b<int(v.size());b++)for(int c=b+1;c<int(v.size());c++){
    int E=(dst(v[a],v[b])==2)+(dst(v[a],v[c])==2)+(dst(v[b],v[c])==2);
    if(E>=2)count+=cnt(ok[a]&ok[b]&ok[c],10-n,ok);
    for(int d=c+1;d<int(v.size());d++){
      int bd=(dst(v[a],v[d])==2)+(dst(v[b],v[d])==2)+(dst(v[c],v[d])==2);
      if(E+bd==2){
        if((dst(v[a],v[b])!=2&&dst(v[a],v[c])!=2&&dst(v[a],v[d])!=2)||
           (dst(v[a],v[b])!=2&&dst(v[b],v[c])!=2&&dst(v[b],v[d])!=2)||
           (dst(v[a],v[c])!=2&&dst(v[b],v[c])!=2&&dst(v[c],v[d])!=2)||bd==0)continue;
      }else if(E+bd==6){
        bool common=false;
        for(int k=0;k<8;k++){int z=v[a]^(1<<k);if(dst(z,v[b])==1&&dst(z,v[c])==1&&dst(z,v[d])==1)common=true;}
        if(common)continue;
      }else continue;
      count+=cnt(ok[a]&ok[b]&ok[c]&ok[d],9-n,ok);
    }
  }
  cout<<i<<" "<<j<<" "<<count<<endl;
 }
}
