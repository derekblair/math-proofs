// Exact group expansion on two signed 64-site layers, packed into four uint64s.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using U=std::uint64_t;using Key=std::array<U,4>;using G=std::array<unsigned,64>;
struct Hash{static U m(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
 size_t operator()(Key a)const{return m(a[0])^std::rotl(m(a[1]),11)^std::rotl(m(a[2]),29)^std::rotl(m(a[3]),43);}};
U moved(U x,const G& g){U y=0;while(x){unsigned b=std::countr_zero(x);x&=x-1;y|=U(1)<<g[b];}return y;}
int main(int ac,char**av){
 assert(ac==7);int K=std::atoi(av[1]),active=std::atoi(av[2]);
 assert(0<K&&K<=18&&(active==0||active==1));
 std::ifstream f(av[3]),group(av[4]),bank(av[5]),pins(av[6]);std::string label,line;
 std::array<int,64> F{};assert(bool(f>>label)&&label=="rep"&&pins&&group&&bank);
 for(int& x:F)assert(bool(f>>x)&&std::abs(x)<=1);
 std::vector<G> map;G s{};
 while(group>>s[0]){
  for(int i=1;i<64;i++)assert(bool(group>>s[i]));
  U seen=0;for(int x=0;x<64;x++){
   assert(s[x]<64&&F[x]==F[s[x]]&&!(seen>>s[x]&1));seen|=U(1)<<s[x];
   int y=0;for(int i=0;i<6;i++)if(x>>i&1)y^=s[1<<i];
   assert(s[x]==unsigned(y));
  }
  assert(std::find(map.begin(),map.end(),s)==map.end());map.push_back(s);
 }
 assert(map.size()==144);
 std::unordered_set<Key,Hash> allowed,out;
 const int side=active?0:1;
 auto parse=[&](std::istringstream& is,bool complete){
  Key k{};int x,t,prev=-1,n=0;char c;
  while(is>>x>>c>>t){
   assert(prev<x&&x<(complete?128:64)&&c==':'&&std::abs(t)==1&&(!F[x&63]||F[x&63]==t));prev=x;
   k[(complete?(x>>6):side)*2+(t<0)]|=U(1)<<(x&63);++n;
  }
  assert(is.eof()&&n>0&&(!complete||n==K));return k;
 };
 while(std::getline(bank,line)){std::istringstream is(line);assert(allowed.insert(parse(is,false)).second);}
 size_t count=0;
 while(std::getline(pins,line)){
  std::istringstream is(line);int n,z,h;
  assert(bool(is>>label>>n>>z>>h)&&label=="pin"&&n==K&&z==64&&h==0);
  Key v=parse(is,true),a=v;a[(1-side)*2]=a[(1-side)*2+1]=0;assert(allowed.contains(a));++count;
  for(const auto& g:map)out.insert({moved(v[0],g),moved(v[1],g),moved(v[2],g),moved(v[3],g)});
 }
 std::vector<Key> rows(out.begin(),out.end());std::sort(rows.begin(),rows.end());
 for(auto k:rows){
  std::cout<<"pin "<<K<<" 64 0";
  for(int j=0;j<2;j++)for(U x=k[2*j]|k[2*j+1];x;x&=x-1){
   int i=std::countr_zero(x);int s=k[2*j]>>i&1?1:-1;std::cout<<' '<<(64*j+i)<<':'<<s;
  }
  std::cout<<'\n';
 }
 std::cerr<<"signed orbit expansion "<<count<<" representative pins, "<<rows.size()<<" raw pins\n";
}
