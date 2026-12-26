#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int dot(int a,int b){return popcount(unsigned(a&b))&1;}
struct Basis{
 array<int,8>B{}; int rank=0;
 void add(int x){while(x){int j=bit_width(unsigned(x))-1;if(!B[j]){B[j]=x;++rank;return;}x^=B[j];}}
 bool perp(int v)const{for(int x:B)if(dot(v,x))return false;return true;}
};
unsigned feasible(const vector<int>&H){
 Basis R;array<bool,256>D{};int m=H.size();for(int h:H){R.add(h);D[h]=true;}
 unsigned f=0;
 if(R.rank<=6)f|=1;
 if(R.rank<=6 || (R.rank==7&&m<=24))f|=2;
 if(R.rank<=6&&m<=13)f|=8;
 if((R.rank<=6&&m<=21)||(R.rank<=7&&m<=13))return f|4;
 if(m<=12){
  int l=0;array<int,256>L{};
  for(unsigned i=0;i<H.size();i++)for(unsigned j=i+1;j<H.size();j++){
   int h=H[i]^H[j];if(h<=H[j]||!D[h])continue;
   ++l;if(++L[H[i]]>1||++L[H[j]]>1||++L[h]>1)return f;
  }
  if(l==m-R.rank)return f|4;
 }
 return f;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);unsigned n=0;uint64_t total=0;map<int,int> rcount, counts;
 array<uint64_t,16> flags{};string s;
 while(getline(cin,s)){
  if(!s.starts_with("code "))continue;
  int id;istringstream in(s.substr(5));in>>id;
  array<int,26>P{};array<int,256> used{};int x=0,dup=0;
  for(int &p:P){assert(in>>p&&p>0&&used[p]<2);if(used[p]++) {assert(!dup);dup=p;}x^=p;}
  assert(x==0);++n;
  vector<int>N,V18,V16;
  for(int d=1;d<256;d++){
   int w=0;for(int p:P)w+=dot(p,d);
   assert(w==10||w==12||w==14||w==16||w==18);
   if(w==10)N.push_back(d);
   if(w==16)V16.push_back(d);
   if(w==18)V18.push_back(d);
  }
  for(unsigned ci=0;ci<P.size();ci++){
   int c=P[ci];
   if(dup&&(c!=dup||find(P.begin(),P.end(),c)!=P.begin()+ci))continue;
   Basis G;for(int d:V18)if(!dot(d,c))G.add(d);
   for(int a=1;a<256;a++){
    if(used[a]||a>=(a^c)||used[a^c]||!G.perp(a))continue;
    if(none_of(N.begin(),N.end(),[&](int d){return dot(c,d)||!dot(a,d);}))continue;
    vector<int>H=V18;
    for(int d:V16)if(!dot(c,d)&&dot(a,d))H.push_back(d);
    sort(H.begin(),H.end());
    if(total%131==0){
     array<bool,256> seen{};assert(!used[a]&&!used[a^c]&&a!=(a^c));
     for(int d=1;d<256;d++){
      int w=dot(a,d)+dot(a^c,d);
      for(unsigned j=0;j<P.size();j++)if(j!=ci)w+=dot(P[j],d);
      assert(w>=10&&w<=18&&w%2==0);seen[d]=w==18;
     }
     for(int d=1;d<256;d++)assert(seen[d]==binary_search(H.begin(),H.end(),d));
    }
    total++;
    Basis R;for(int d:H)R.add(d);
    rcount[R.rank]++;counts[H.size()]++;
    unsigned f=feasible(H);flags[f]++;
    if(f)cout<<"surviving necessary cover "<<id<<" split "<<c<<" into "<<a<<" and "<<(a^c)<<" c9 "<<H.size()<<" rank "<<R.rank<<" flags "<<f<<"\n";
   }
  }
 }
 assert(n==35323);
 cout<<"parent codes "<<n<<" eligible split occurrences "<<total<<'\n';
 for(auto [r,m]:rcount)cout<<"C9 rank "<<r<<" count "<<m<<'\n';
 for(auto [r,m]:counts)cout<<"C9 size "<<r<<" count "<<m<<'\n';
 for(unsigned j=0;j<16;j++)if(flags[j])cout<<"flags "<<j<<" count "<<flags[j]<<'\n';
}
