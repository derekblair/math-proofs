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
int rankv(const vector<unsigned>&V){
 array<unsigned,8>A{};
 for(unsigned x:V)while(x){unsigned j=bit_width(x)-1;if(A[j])x^=A[j];else{A[j]=x;break;}}
 int r=0;for(auto a:A)if(a)r++;return r;
}
unsigned localRelation(const vector<unsigned>&P){
 array<unsigned,9>A{},B{};unsigned rel=0;
 for(unsigned i=0;i<P.size();i++){
  unsigned v=256|P[i],l=1u<<i;
  while(v){
   unsigned j=bit_width(v)-1;
   if(!A[j]){A[j]=v;B[j]=l;break;}
   v^=A[j];l^=B[j];
  }
  if(!v){assert(!rel);rel=l;}
 }
 return rel;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string s;array<map<pair<int,int>,int>,9>C;
 int n=0, totalColoop=0; map<int,int> candidate,lowComplement;
 while(getline(cin,s)){
  if(!s.starts_with("code "))continue;
  istringstream in(s.substr(5));int id;in>>id;array<unsigned,26>P;for(auto &x:P)assert(in>>x);
  array<vector<unsigned>,9>N;
  array<int,256> sizes{},marks{};
  for(unsigned d=1;d<256;d++){
   vector<unsigned>X{0};int w=0;
   for(auto x:P){int b=popcount(d&x)&1;w+=b;if(!b)X.push_back(x);}
   sizes[d]=min(w,27-w);
   if(w!=18)continue;
   auto r=localRelation(X);
   assert(X.size()==9&&r);
   int k=popcount(r);
   assert(k==4||k==6||k==8);
   bool in=r&1;
   marks[d]=k+(in?1:0);
   N[(k-4)/2].push_back(d);
   N[in?3:4].push_back(d);
   if(k!=8)N[5].push_back(d);
   if(k!=6)N[6].push_back(d);
   if(k!=4)N[7].push_back(d);
   N[8].push_back(d);
  }
  int cols=0;
  for(auto d:N[4]){
   vector<unsigned>X{0};for(auto x:P)if(!(popcount(d&x)&1))X.push_back(x);
   int match=0;
   for(unsigned e=1;e<256;e++)if(sizes[e]==9&&sizes[e^d]==11){
    bool isolate=true;
    for(unsigned j=1;j<9;j++)if(!(popcount(e&X[j])&1)){isolate=false;break;}
    if(isolate){match++;assert(marks[e]&&!(marks[e]&1));}
   }
   assert(match==1);cols++;
  }
  assert(cols%2==0);
  totalColoop+=cols;
  ++n;
  auto &G=N[5];
  unsigned V=rankv(G),m=G.size();
  int minimum=255;
  for(unsigned a=1;a<256;a++){
   int x=0;for(auto d:G)x+=popcount(a&d)&1;
   minimum=min(minimum,x);
  }
  lowComplement[minimum]++;
  if(V<8)candidate[0]++;
  else if(m<=12){
   array<int,256> inc{};int lines=0;
   for(size_t i=0;i<G.size();i++)for(size_t j=i+1;j<G.size();j++){
    unsigned a=G[i],b=G[j],c=a^b;
    if(c>b&&binary_search(G.begin(),G.end(),c)){++inc[a];++inc[b];++inc[c];lines++;}
   }
   if(lines==int(m)-8&&*max_element(inc.begin(),inc.end())<=1)candidate[1]++;
  }
  for(int j=0;j<9;j++)C[j][{int(N[j].size()),rankv(N[j])}]++;
  cout<<"code "<<id;
  for(int j=0;j<9;j++)cout<<' '<<N[j].size()<<':'<<rankv(N[j]);
  cout<<'\n';
 }
 assert(n==35257);
 for(int j=0;j<9;j++){
  int c=256,r=8,z=0,maxc=0,g=0;
  for(auto [k,w]:C[j]){c=min(c,k.first);maxc=max(maxc,k.first);r=min(r,k.second);if(!k.first)z+=w;if(k.second==8)g+=w;}
  cout<<"group "<<j<<" minimum "<<c<<" max "<<maxc<<" minrank "<<r<<" absent "<<z<<" rank8 "<<g<<'\n';
 }
 cout<<"z-coloop incidences "<<totalColoop<<'\n';
 for(auto [m,p]:lowComplement)cout<<"short-circuit hyperplane outside minimum "<<m<<" : "<<p<<'\n';
 cout<<"short-circuit rank-eight ordinary pair cover not excluded "<<candidate[0]<<" lower-rank group "<<candidate[1]<<" independent-plane group\n";
}
