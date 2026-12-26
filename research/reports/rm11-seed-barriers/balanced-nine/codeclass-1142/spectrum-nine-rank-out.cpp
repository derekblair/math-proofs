#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
int rankv(const vector<unsigned>&V){
 array<unsigned,8>A{};
 for(unsigned x:V)while(x){
  unsigned j=bit_width(x)-1;
  if(A[j])x^=A[j];else{A[j]=x;break;}
 }
 int r=0;for(auto a:A)if(a)r++;return r;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string s;map<int,int>R,J;map<pair<int,int>,int>K;
 int total=0,least9=255,least10=255,leastShort=255;
 array<int,9> certainClock{};
 while(getline(cin,s)){
  if(!s.starts_with("code "))continue;
  istringstream in(s.substr(5));
  int id;in>>id;
  array<unsigned,26>P;for(auto&x:P)assert(in>>x);
  vector<unsigned>C,N;
  for(unsigned d=1;d<256;d++){
   int v=0;for(unsigned x:P)v+=(popcount(d&x)&1);
   if(v==18)C.push_back(d);
   if(v==10)N.push_back(d);
  }
  int r=rankv(C),cosetFloor=256;
  for(unsigned n=1;n<256;n++){
   int h=0;for(unsigned d:C)h+=popcount(n&d)&1;
   cosetFloor=min(cosetFloor,h);
  }
  ++total;R[r]++;K[{r,C.size()}]++;
  if(r==7){cout<<"R7 "<<id;for(auto x:C)cout<<" "<<x;cout<<"\n";}
  J[cosetFloor]++;
  least9=min(least9,int(C.size()));least10=min(least10,int(N.size()));leastShort=min(leastShort,int(C.size()+N.size()));
  for(int i=0;i<9;i++)if(r>i)certainClock[i]++;
 }
 assert(total==35257);
 cout<<"total "<<total<<" min c9 "<<least9<<" min c10 "<<least10<<" min short "<<leastShort<<'\n';
 for(auto [r,n]:R)cout<<"span rank "<<r<<" count "<<n<<'\n';
 for(auto [k,n]:K)cout<<"rank/c9 "<<k.first<<' '<<k.second<<" count "<<n<<'\n';
 for(auto [f,n]:J)cout<<"hyperplane complement minimum "<<f<<" count "<<n<<'\n';
 for(int i=0;i<9;i++)if(certainClock[i])cout<<"all correction spans rank "<<i<<" miss a nine-direction for "<<certainClock[i]<<" spectra\n";
}
