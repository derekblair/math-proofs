// Independently check the mathematical constraints on every emitted pin.
// Does not check completeness, orbit representatives, or the mean replay.
#include <array>
#include <bit>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
constexpr int n=128;
using V=array<int,n>;
int ch(unsigned x,unsigned y){return (popcount(x&y)&1) ? -1:1;}
void check(bool v,const char* m){if(!v){cerr<<m<<'\n';exit(1);}}
int main(int argc,char**argv){
 check(argc>=5,"usage: base k expected-weight pins [pins ...]");
 ifstream base(argv[1]);string s;base>>s;check(s=="rep","invalid base");
 int k=stoi(argv[2]),weight=stoi(argv[3]);V f{},a{};
 int wt=0,sp=0;
 for(int &v:f){check(bool(base>>v)&&abs(v)<=1,"bad chart value");wt+=v!=0;}
 check(wt==weight,"chart weight differs");
 for(int y=0;y<n;y++){
  check(bool(base>>a[y]),"chart spectrum missing");int direct=0;
  for(int x=0;x<n;x++)direct+=ch(x,y)*f[x];
  check(direct==a[y],"chart transform differs");sp+=a[y]%3!=0;
 }
 const int threshold=2*k-2*((43-12+20+4*12-sp-wt)/3);
 array<array<uint64_t,2>,n> chars{};
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)
  if(ch(x,y)<0)chars[x][y/64]|=uint64_t(1)<<(y%64);
 const bool directCheck=getenv("VERIFY_DIRECT")!=nullptr;
 for(int file=4;file<argc;file++){
  ifstream in(argv[file]);check(bool(in),"pins file unreadable");string line;long long rows=0,tests=0;array<long long,13> byQuota{};
  while(getline(in,line)){
   istringstream ls(line);int kk,z,h;check(bool(ls>>s>>kk>>z>>h)&&s=="pin"&&kk==k&&0<z&&z<n&&0<=h&&h<=1,"bad pin header");
   vector<pair<int,int>> corr;
   int q=0,up=0,prev=-1;V c{},w{};array<uint64_t,2> negative{};
   while(ls>>s){
    const auto a=s.find(':');check(a!=string::npos,"malformed point");
    int x=stoi(s.substr(0,a)),v=stoi(s.substr(a+1));
    check(prev<x&&x<n&&abs(v)==1&&(!f[x]||f[x]==v),"bad correction");
    corr.emplace_back(x,v);c[x]=v;q+=!f[x];prev=x;
   }
   check(int(corr.size())==k&&q<=12-k,"wrong correction budget");
   for(int y=0;y<n;y++){
    int t=0;for(auto [x,v]:corr)t+=v*ch(x,y);
    int p=a[y]-3*t;
    switch(p){
     case 6:case -2:case -10:case -18:w[y]=1;break;
     case -6:case 2:case 10:case 18:w[y]=-1;break;
     default:check(false,"residual outside palette");
    }
    if(w[y]<0)negative[y/64]|=uint64_t(1)<<(y%64);
   }
   // Compute the inverse directly, rather than via the generator's butterfly.
   for(int x=0;x<n;x++){
    const int inverse=n-2*(popcount(chars[x][0]^negative[0])+popcount(chars[x][1]^negative[1]));
    if(directCheck){
     int direct=0;for(int y=0;y<n;y++)direct+=ch(x,y)*w[y];
     check(inverse==direct,"packed inner product and direct sum differ");
    }
    if(ch(x,z)==(h?-1:1)){
     check(abs(inverse)==16,"wrong active coset coefficient");
     check(!c[x]||inverse==16*c[x],"sign conflict on active coset");
    }else{
     check(inverse==0,"wrong inactive coset coefficient");
     up+=!f[x];up-=bool(f[x])&&bool(c[x]);
    }
   }
   check(up>=threshold+4*q,"capacity test failed");
   // Enumerate quotas by the direct capacity inequality; this count
   // should match independently the exact number of mean-screen calls.
   for(int p=q;p+k<=12;p++)if(threshold+4*p<=up){
    ++tests;++byQuota[p];
   }
   ++rows;
  }
  check(in.eof(),"pins read error");cout<<argv[file]<<" rows "<<rows<<" tests "<<tests<<" quota";
  for(int p=0;p+k<=12;p++)cout<<' '<<byQuota[p];
  cout<<'\n';
 }
}
