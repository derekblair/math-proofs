#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
using I=uint64_t;
using V=std::array<int,12>;
std::array<std::array<int,4>,27> t;
std::array<std::array<int,27>,27> trans;
std::array<std::vector<U>,27> banned;
std::array<I,10> counts;
std::set<U> tri,six;
std::vector<int> seq,sup;
int lo[12],hi[12],h[12],color[18];
I orbits=0,profiles=0,nodes=0;
int mod(int c){return (c+3)%3;}
void simpleGeometry(){
 for(int q=0;q<27;q++)for(int d=1;d<8;d++){
  U bits=0;
  for(int z=0;z<3;z++){
   int u=0;
   for(int r=3;r>=1;r--)u=3*u+(t[q][r]+((d>>(r-1))&1)*z)%3;
   bits|=1u<<u;
  }
  tri.insert(bits);
 }
 assert(tri.size()==63);
 using Dict=std::map<V,std::vector<U>>;
 std::array<Dict,3> by;
 for(int hue=0;hue<3;hue++)for(int i=0;i<27;i++)for(int j=i+1;j<27;j++){
  V s{};
  for(int r=0;r<4;r++){
   ++s[3*r+mod(hue-t[i][r])];++s[3*r+mod(hue-t[j][r])];
  }
  by[hue][s].push_back((1u<<i)|(1u<<j));
 }
 for(auto const&[a,A]:by[0])for(auto const&[b,B]:by[1]){
  V c{};bool ok=true;
  for(int j=0;j<12;j++){c[j]=2-a[j]-b[j];ok &= c[j]>=0;}
  if(!ok)continue;
  auto p=by[2].find(c);if(p==by[2].end())continue;
  for(U x:A)for(U y:B)if(!(x&y))for(U z:p->second)if(!((x|y)&z)){
   U mask=x|y|z;
   bool has3=false;
   for(U u:tri)if((mask&u)==u){has3=true;break;}
   if(!has3)six.insert(mask);
  }
 }
 assert(six.size()==6858);
}
bool smallWord(int j){
 nodes++;
 int n=seq.size();
 if(j==n){
  for(int a=0;a<12;a++)if(h[a]<lo[a]||h[a]>hi[a])return false;
  return true;
 }
 int type=seq[j], from=0;
 if(j&&seq[j]==seq[j-1])from=color[j-1];
 for(int u=from;u<3;u++){
  color[j]=u;
  for(int r=0;r<4;r++)h[3*r+mod(u-t[type][r])]++;
  bool ok=true;
  for(int a=0;a<12;a++)if(h[a]>hi[a]||h[a]+n-j-1<lo[a]){ok=false;break;}
  if(ok&&smallWord(j+1))return true;
  for(int r=0;r<4;r++)h[3*r+mod(u-t[type][r])]--;
 }
 return false;
}
void fibers(){
 const int s=sup.size();
 for(U mask=0;mask<(1u<<s);mask++){
  int n=s+__builtin_popcount(mask);
  if(n%3!=1)continue;
  int k=n/3;
  for(int r=0;r<4;r++)for(int c=0;c<3;c++){
   lo[3*r+c]= r==0 ? k+(c==2) : std::max(0,k-r);
   hi[3*r+c]= r==0 ? k+(c==2) : std::min(n,k+r+1);
   h[3*r+c]=0;
  }
  seq.clear();
  for(int i=s-1;i>=0;i--){
   seq.push_back(sup[i]);
   if((mask>>i)&1u)seq.push_back(sup[i]);
  }
  if(!smallWord(0)){std::cerr<<"failed n="<<n<<" mask="<<mask<<'\n'; std::exit(2);}
  ++profiles;
 }
}
void supports(int n,U mask){
 if(n<0){
  ++counts[sup.size()];
  if(sup.empty())return;
  for(int d=1;d<27;d++){
   U other=0;
   for(int i:sup)other|=1u<<trans[d][i];
   if(other<mask)return;
  }
  ++orbits;
  fibers();return;
 }
 bool add=true;
 for(U q:banned[n])if((q&mask)==q){add=false;break;}
 if(add){sup.push_back(n);supports(n-1,mask|(1u<<n));sup.pop_back();}
 supports(n-1,mask);
}
int main(){
 for(int j=0;j<27;j++)t[j]={0,j%3,(j/3)%3,j/9};
 for(int i=0;i<27;i++)for(int j=0;j<27;j++)
  trans[i][j]=(t[i][1]+t[j][1])%3+3*((t[i][2]+t[j][2])%3)+9*((t[i][3]+t[j][3])%3);
 simpleGeometry();
 for(auto const& X:{tri,six})for(U v:X){
  int least=__builtin_ctz(v);
  banned[least].push_back(v^(1u<<least));
 }
 supports(26,0);
 std::cout<<"triples "<<tri.size()<<" sextuples "<<six.size()<<'\n';
 std::cout<<"support counts";for(auto n:counts)std::cout<<' '<<n;std::cout<<'\n';
 std::cout<<"translation orbits "<<orbits<<" multiplicity profiles "<<profiles<<" nodes "<<nodes<<'\n';
}
