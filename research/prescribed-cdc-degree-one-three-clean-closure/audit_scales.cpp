#include <array>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
static constexpr long long target=25600;
int main(){
 string line;
 ifstream f("corner-tables.txt");
 array<long long,10> count{};
 while(getline(f,line)){
  const size_t split=line.find('|');
  if(split==string::npos)continue;
  array<long long,512> A{};
  istringstream input(line.substr(0,split));
  for(auto &v:A) if(!(input>>v)) return 2;
  vector<int> hi;
  for(int j=0;j<512;++j) if(A[j]>=target) hi.push_back(j);
  vector<pair<int,int>> types;
  for(int k:hi) for(int L=0;L<512;++L) types.emplace_back(L,k&~L);
  sort(types.begin(),types.end());
  types.erase(unique(types.begin(),types.end()),types.end());
  for(auto [L,R]:types){
   vector<int> J;
   for(int j=0;j<9;++j) if(L>>j&1)J.push_back(j);
   int d=J.size(),n=1<<d;
   vector<long long> B(n);
   for(int k=0;k<n;++k){
    int b=R;
    for(int i=0;i<d;++i) if(k>>i&1)b|=1<<J[i];
    B[k]=A[b];
   }
   long long den=1LL<<(2*d);
   bool good=false;
   for(int c=0;c<n&&!good;++c){
    long long sum=0;
    for(int k=0;k<n;++k){
     long long w=1;
     for(int i=0;i<d;++i){
      int h=(c>>i&1)+1;
      w*=(k>>i&1)?4-h:h;
     }
     sum+=w*B[k];
    }
    good=sum>=target*den;
   }
   if(good){
    ++count[d];
    cout<<line.substr(split+1)<<" | ";
    for(int j=0;j<9;++j)cout<<(L>>j&1?2:R>>j&1?1:0)<<' ';
    cout<<'\n';
   }
  }
 }
 for(int i=0;i<10;++i)cerr<<i<<' '<<count[i]<<'\n';
}
