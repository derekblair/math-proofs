#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
using namespace std;
constexpr int E=9,N=7,D=1<<14,W=6561;
using Order=array<int,9>;
array<int,10> pow3={1,3,9,27,81,243,729,2187,6561,19683};
array<array<unsigned short,128>,W> freq;
array<array<int,8>,W> digits;
array<bool,19683> good;
vector<pair<int,int>> pairs;
void setup() {
 for(int m=0;m<128;m++){
  auto go=[&](auto const&self,int s,int i,int q)->void{
   if(i==N){
    freq[q+(s-1)*pow3[i]][m]+=D>>(N+popcount(unsigned(m)));
    return;
   }
   for(int h=1;h<=3;h++)if(h!=s){
    int out=h^s;
    for(int c=1;c<=3;c++)if((c!=out)==bool(m>>i&1))self(self,c,i+1,q+(h-1)*pow3[i]);
   }
  };
  go(go,1,0,0);
  unsigned tot=0;for(auto r:freq)tot+=r[m];assert(tot==D);
 }
 for(int i=0;i<W;i++){int q=i;for(int j=0;j<8;j++)digits[i][j]=q%3+1,q/=3;}
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(a||b!=1)pairs.emplace_back(a,b);
 for(int q=0;q<19683;q++){
  array<int,8>X{};int n=0,w=q;
  for(auto [a,b]:pairs){
   int c=w%3+1;w/=3;int v=(c<<(2*a)^c<<(2*b))&255;
   while(v){
    int k=bit_width(unsigned(v))-1;
    if(X[k])v^=X[k];else {X[k]=v;++n;break;}
   }
  }
  good[q]=(n==8);
 }
}
vector<Order> automs(){
 vector<Order>P;array<int,5>x{0,1,2,3,4};
 do {
  if(min(x[0],x[1])!=0||max(x[0],x[1])!=1)continue;
  Order s{};
  for(int j=0;j<9;j++){
   auto [a,b]=pairs[j];pair<int,int> N=minmax(x[a],x[b]);
   s[j]=find(pairs.begin(),pairs.end(),N)-pairs.begin();
  }
  P.push_back(s);
 }while(next_permutation(x.begin(),x.end()));
 return P;
}
int main(int argc,char**argv){
 assert(argc==2);ofstream f(argv[1],ios::binary);
 setup();auto P=automs();assert(P.size()==12);
 unsigned maxp=0;int ord=0,larger=0;
 Order x{0,1,2,3,4,5,6,7,8},arg=x;int argf=0;
 do {
  if(x[7]>x[8])continue;
  bool can=true;
  for(auto &p:P){
   Order y=x;for(int &j:y)j=p[j];
   if(y[7]>y[8])swap(y[7],y[8]);
   if(y<x){can=false;break;}
  }
  if(!can)continue;
  ++ord;
  array<unsigned short,128> count{};
  for(int q=0;q<W;q++){
   if(digits[q][0]==1)continue; // Fixed incoming stem hue 1.
   int Q=0;
   for(int j=0;j<7;j++)Q+=(digits[q][j]-1)*pow3[x[j]];
   int stem=digits[q][7],a=1+(stem==1),b=a^stem;
   int t=Q+(a-1)*pow3[x[7]]+(b-1)*pow3[x[8]];
   int s=Q+(b-1)*pow3[x[7]]+(a-1)*pow3[x[8]];
   if(!good[t]&&!good[s])for(int m=0;m<128;m++)count[m]+=freq[q][m];
  }
  for(auto y:count){f.put(y&255);f.put(y>>8);}
  auto v=max_element(count.begin(),count.end());
  if(*v>maxp){maxp=*v;arg=x;argf=v-count.begin();}
  larger+=*v>=21*D/32;
 }
 while(next_permutation(x.begin(),x.end()));
 assert(ord==15120);
 cout<<"cases "<<ord<<" x 128 exact max "<<maxp<<"/"<<D<<" at";
 for(int i:arg)cout<<" "<<i;
 cout<<" flags "<<argf<<" bad orders "<<larger<<endl;
}
