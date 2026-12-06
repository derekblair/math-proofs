#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 uint64_t total=0, edges=0;unsigned maxD=0,maxH=0,maxRatio=0;
 string s;
 while(getline(cin,s)){
  if(!s.starts_with("code "))continue;
  istringstream in(s.substr(5));unsigned id;in>>id;
  array<unsigned,27>P{};for(unsigned j=1;j<27;j++)assert(in>>P[j]);
  array<unsigned,256>C{},W{},I{};
  for(unsigned d=1;d<256;d++){
   for(unsigned i=0;i<P.size();i++)if(popcount(d&P[i])&1)C[d]|=1u<<i;
   W[d]=popcount(C[d]);
  }
  unsigned E=0,H=0,coloop10=0;
  for(unsigned d=1;d<256;d++)if(W[d]==10){
   // Literal distinct restrictions by complement equivalence on the ten-site side.
   unsigned ms=0;
   for(unsigned e=1;e<256;e++){
    unsigned x=popcount(C[d]&C[e]);
    if(x==1||x==9)ms|=(x==1?C[d]&C[e]:C[d]&~C[e]);
   }
   unsigned k=0;
   for(unsigned e=1;e<256;e++)if(W[e]==10&&W[d^e]==18){
    assert(popcount(C[d]&C[e])==1);
    ++k;++I[d^e];
   }
   assert(k==popcount(ms)&&k<=4);
   coloop10+=k>0;maxD=max(maxD,k);E+=k;
  }
  for(unsigned d=1;d<256;d++)if(W[d]==18){
   ++H;assert(I[d]<=10&&(I[d]%2==0));maxH=max(maxH,I[d]);
  }
  assert(H&&E<=10*H&&coloop10<=E);
  maxRatio=max(maxRatio,coloop10*100/H);
  ++total;edges+=E/2;
 }
 assert(total==35257);
 cout<<total<<" spectra, "<<edges<<" ten-ten edges, peak ten degree "<<maxD
     <<", peak nine multiplicity "<<maxH<<", max floor(100*coloop-bearing tens/nines) "<<maxRatio<<'\n';
}
