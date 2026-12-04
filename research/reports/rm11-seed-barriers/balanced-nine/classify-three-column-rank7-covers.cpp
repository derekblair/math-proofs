#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
int pc(U b){return popcount(uint64_t(b))+popcount(uint64_t(b>>64));}
int tz(U b){return uint64_t(b)?countr_zero(uint64_t(b)):64+countr_zero(uint64_t(b>>64));}
int countH=0;uint64_t calls=0,term=0,witnessCount=0;
array<U,128>A{};
array<int,26> expected={1,0,2,3,14,34,28,20,17,6,2,1,0};
vector<array<unsigned,3>> lines;
vector<int>target;
int m=18,targetLines=0;
map<int,uint64_t>S;
bool weight(U q){
 array<int,26> V{};
 for(U d:A)++V[pc(d&q)];
 if(pc(q)==m){for(int i=0;i<=m;i++)if(V[i]!=expected[i])return false;return true;}
 int n=pc(q)-m,i=0;
 for(int j=0;j<26;j++)for(int k=0;k<V[j];k++,i++){
  const int z=target[i];
  if(j<z||j>z+n)return false;
 }
 return true;
}
bool exact(U q,U removed){
 ++calls;
 const int n=pc(q);
 if(n<m)return false;
 if(!weight(q))return false;
 array<unsigned,3> best{};
 int quality=-1,actualLines=0;
 for(auto l:lines){
  const U x=(U(1)<<l[0])|(U(1)<<l[1])|(U(1)<<l[2]);
  if((q&x)!=x)continue;
  ++actualLines;
  if(targetLines)continue;
  if(n==m)return false;
  // First-unremoved ordering: omit one point while protecting previously considered ones.
  int v=pc(x&removed);
  if(v>quality){best=l;quality=v;if(v==2)break;}
 }
 if(quality>=0){
  for(auto p:best){
   const U b=U(1)<<p;if(b&removed)continue;
   if(exact(q^b,removed))return true;
   removed|=b;
  }
  return false;
 }
 if(n==m){if(actualLines!=targetLines)return false;++term;return true;}
 for(U z=q&~removed;z;z&=z-1){
  const U b=z&-z;
  if(exact(q^b,removed))return true;
  removed|=b;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc>1)m=stoi(argv[1]);
 assert(m==18||m==22);
 if(m==18)expected={1,0,0,0,0,2,7,18,25,28,22,12,6,2,3,2,0,0,0};
 if(m==22){expected={1,0,0,0,0,0,0,4,7,14,28,32,16,8,10,4,0,2,2,0,0,0,0};targetLines=2;}
 ios::sync_with_stdio(false);cin.tie(nullptr);
 for(unsigned d=0;d<128;d++)for(unsigned i=1;i<128;i++)if(popcount(d&i)&1)A[d]|=U(1)<<i;
 for(int i=0;i<=m;i++)for(int j=0;j<expected[i];j++)target.push_back(i);
 assert(target.size()==128);
 set<pair<uint64_t,uint64_t>> Done;
 string s;
 while(getline(cin,s)){
  if(!s.starts_with("subset "))continue;
  uint64_t lo,hi;istringstream in(s.substr(7));in>>hex>>lo>>hi;
  if(!Done.insert({lo,hi}).second)continue;
  U h=(U(hi)<<64)|lo;
  if(pc(h)<m||!weight(h))continue;
  ++countH;
  lines.clear();
  for(U p=h;p;p&=p-1)for(U q=p&(p-1);q;q&=q-1){
   const unsigned a=tz(p),b=tz(q),c=a^b;
   if(c>b && (h>>c&1))lines.push_back({a,b,c});
  }
  if(exact(h,0)){
   ++witnessCount;S[pc(h)]++;
   cout<<"possible "<<hex<<lo<<' '<<hi<<dec<<" high-size "<<pc(h)<<'\n';
  }
 }
 cout<<"distinct high sets "<<Done.size()<<" pass monotone weight "<<countH<<" recursion "<<calls<<" exact terminals "<<term<<" surviving high sets "<<witnessCount<<'\n';
 for(auto F:S)cout<<"surviving size/count "<<F.first<<' '<<F.second<<'\n';
}
