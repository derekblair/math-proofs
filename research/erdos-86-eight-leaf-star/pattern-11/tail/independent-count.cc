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
uint64_t clique(I mask,int k,const vector<I>& ok){
 if(k<0)return 0;
 if(k==0)return 1;
 uint64_t n=0;
 while(pop(mask)>=k){int j=pick(mask);mask^=I(1)<<j;n+=clique(mask&ok[j],k-1,ok);}
 return n;
}
int main(){
 int i,p,n;uint64_t count[2][2]={},comp[2][2]={},seen[2][2]={};
 while(cin>>i>>p>>n){
  if(i<0||i>1||(p!=6&&p!=8)||n<1||n>13)return 2;
  vector<int>W(n);for(int& x:W)if(!(cin>>x))return 2;
  vector<int>V;
  for(int x=0;x<256;x++)if(popcount(unsigned(x))>=4&&!(popcount(unsigned(x))&1)
      &&all_of(W.begin(),W.end(),[&](int y){return dst(x,y)>=4;}))V.push_back(x);
  vector<I> ok(V.size());I mask=0;
  for(int a=0;a<int(V.size());a++){
   mask|=I(1)<<a;
   for(int b=0;b<int(V.size());b++)if(dst(V[a],V[b])>=4)ok[a]|=I(1)<<b;
  }
  uint64_t z=0;
  if(p==8)z=clique(mask,13-n,ok);
  else for(int a=0;a<int(V.size());a++)for(int b=a+1;b<int(V.size());b++)
    if(dst(V[a],V[b])==2)z+=clique(ok[a]&ok[b],11-n,ok);
  int j=(p-6)/2;count[i][j]+=z;comp[i][j]+=bool(z);seen[i][j]++;
 }
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)
  cout<<i<<" "<<6+2*j<<" "<<count[i][j]<<" "<<comp[i][j]<<" "<<seen[i][j]<<endl;
}
