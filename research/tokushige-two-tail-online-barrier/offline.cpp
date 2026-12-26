#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using V=std::array<int,4>;
using Orbit=std::array<V,3>;
V add(V x,V y){for(int c=0;c<4;++c)x[c]+=y[c];return x;}
bool good(V s){
 int a=1-s[0]-s[1],b=1-s[2]-s[3];
 return -4<=s[0]&&s[0]<=5&&-4<=s[1]&&s[1]<=5&&-4<=a&&a<=5
    && -5<=s[2]&&s[2]<=6&&-5<=s[3]&&s[3]<=6&&-5<=b&&b<=6;
}
std::set<Orbit> gen(){
 std::set<Orbit> C;
 for(int d:{1,2})for(int a=0;a<=3*d;++a)for(int b=0;b<=3*d-a;++b)
 for(int x=0;x<=3*d;++x)for(int y=0;y<=3*d-x;++y){
  int p[3]={a-d,b-d,2*d-a-b},q[3]={x-d,y-d,2*d-x-y};
  Orbit t;
  for(int j=0;j<3;++j)t[j]={p[j],p[(j+1)%3],q[j],q[(j+1)%3]};
  std::sort(t.begin(),t.end()); // rotation label immaterial in offline choice
  if(t!=Orbit{})C.insert(t);   // every shift of a zero block is identical
 }
 return C;
}
int main(int argc,char**argv){
 int maxL=argc>1?std::stoi(argv[1]):3;
 auto T=gen();std::vector<Orbit> v(T.begin(),T.end());
 const int N=v.size();std::cout<<"nonzero distinct centered orbit types "<<N<<'\n';
 std::vector<int> chosen;
 std::uint64_t classes=0, failures=0;
 V initial={1,0,1,0};
 auto solve=[&](auto&&self,V s,int at)->bool{
  if(at==int(chosen.size()))return good(s);
  for(V r:v[chosen[at]])if(self(self,add(s,r),at+1))return true;
  return false;
 };
 auto run=[&](auto&&self,int k,int lo,int runLen)->void{
  if(k==0){
   ++classes;
   if(!solve(solve,initial,0)){
    if(++failures<=8){
     std::cout<<"counterexample";
     for(auto a:chosen){
      std::cout<<" orbit";
      for(auto p:v[a])std::cout<<" ["<<p[0]<<','<<p[1]<<','<<p[2]<<','<<p[3]<<']';
     }
     std::cout<<'\n';
    }
   }
   return;
  }
  for(int a=lo;a<N;++a){
   int runNext=a==lo&&runLen ? runLen+1:1;
   if(runNext>2)continue;  // three identical types may cancel exactly
   chosen.push_back(a);self(self,k-1,a,runNext);chosen.pop_back();
  }
 };
 for(int L=0;L<=maxL;++L){
  classes=0;failures=0;run(run,L,0,0);
  std::cout<<"length "<<L<<" multisets "<<classes<<" failures "<<failures<<'\n'<<std::flush;
  if(failures>0)return 1;
 }
}
