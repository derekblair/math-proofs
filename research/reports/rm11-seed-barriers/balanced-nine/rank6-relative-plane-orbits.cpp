#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
#include <algorithm>
using U=uint64_t;using H=std::array<unsigned,33>;
static constexpr U K[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
U move(U s,int r){
 for(int i=0;i<6;i++)if(r>>i&1){int k=1<<i;s=((s&K[i])<<k)|((s&~K[i])>>k);}
 return s;
}
std::array<int,64> der(U x){
 std::array<int,64> A{};
 for(int r=1;r<64;r++)A[r]=std::popcount(x&move(x,r));
 return A;
}
U bit(int x){return U(1)<<x;}
#include <map>
#include <set>
#include <sstream>

using W=std::array<int,64>;
struct Template{U sites,neg,mask;W d,w;};
W unsigned_w(U sites){
 W out{};
 for(int y=0;y<64;y++){
  int a=0;
  for(U x=sites;x;x&=x-1)a+=1-2*(std::popcount(unsigned(y&std::countr_zero(x)))&1);
  out[y]=std::abs(a);
 }
 return out;
}
std::set<W> profiles(const Template &p,U target,const W& budget,bool first=false,std::set<W>* maps=nullptr){
 auto d=der(target);H td{},pd{};
 for(int i=1;i<64;i++){td[d[i]]++;pd[p.d[i]]++;}
 if(td!=pd)return {};
 std::array<int,63> order{};for(int i=0;i<63;i++)order[i]=i+1;
 std::stable_sort(order.begin(),order.end(),[&](int a,int b){return td[d[a]]<td[d[b]];});
 W dom{},img{};
 int h=1;U span=1;
 for(int e:order){
  if(span&bit(e))continue;
  for(int x=0;x<h;x++){dom[x+h]=dom[x]^e;span|=bit(dom[x+h]);}
  h*=2;if(h==64)break;
 }
 assert(h==64);
 std::set<W> out;
 auto walk=[&](auto&& self,int h,U ispan)->void{
  if(first&&!out.empty())return;
  if(h==64){
   U tmp=0;W w{};
   for(int i=0;i<64;i++){
    if(target&bit(dom[i]))tmp|=bit(img[i]);
    w[dom[i]]=p.w[img[i]];
   }
   int o=std::countr_zero(tmp);bool phase=false;
   for(U x=p.mask;x;x&=x-1)if(move(tmp,o^std::countr_zero(x))==p.mask){phase=true;break;}
   if(phase){
    out.insert(w);
    if(maps){
     W map;for(int i=0;i<64;i++)map[dom[i]]=img[i];
     maps->insert(map);
    }
   }
   return;
  }
  for(int e=1;e<64;e++){
   if(ispan&bit(e))continue;
   bool ok=true;U ext=ispan;
   for(int i=0;i<h;i++){
    int v=img[i]^e,y=dom[i+h];
    if(p.d[v]!=d[y]||p.w[v]>budget[y]){ok=false;break;}
    img[i+h]=v;ext|=bit(v);
   }
   if(ok)self(self,2*h,ext);
  }
 };
 walk(walk,1,1);return out;
}
int main(){
 std::ifstream cats("rank6-low-affine-orbits.log");
 std::map<std::pair<int,int>,std::vector<Template>> P;
 std::string line;
 for(;std::getline(cats,line);){
  if(line.rfind("orbits ",0)==0)continue;
  std::istringstream i(line);int m,n;Template a{};
  assert(i>>m>>n>>std::hex>>a.sites>>a.neg>>a.mask);
  a.w=unsigned_w(a.sites);a.d=der(a.mask);P[{m,n}].push_back(a);
 }
 assert((P[{10,28}].size()==1&&P[{11,29}].size()==2&&P[{11,32}].size()==6));
 U A=0;for(int i=0;i<16;i++){if(0x18e8>>i&1)A|=15ull<<(4*i);if(0x17>>i&1)A|=bit(4*i);}
 W sky;sky.fill(100);
 auto AS=profiles(P.at({10,28}).front(),A,sky,true);assert(AS.size()==1);
 W a=*AS.begin(),cap{};
 for(int y=1;y<64;y++)cap[y]=11-a[y];

 Template p{};p.mask=A;p.d=der(A);p.w=a;
 std::set<W> M;
 auto profilesA=profiles(p,A,a,false,&M);
 assert(profilesA.size()==1&&profilesA.contains(a));
 std::set<std::array<int,3>> R;
 for(int i=1;i<64;i++)for(int j=i+1;j<64;j++){
  int k=i^j;if(k>j)R.insert({i,j,k});
 }
 assert(R.size()==651);
 std::map<int,unsigned> counts;unsigned orbits=0;
 while(!R.empty()){
  auto p=*R.begin();std::set<std::array<int,3>> o;
  for(const auto&f:M){
   std::array<int,3> q={f[p[0]],f[p[1]],f[p[2]]};std::sort(q.begin(),q.end());o.insert(q);
  }
  for(auto q:o)assert(R.erase(q)==1);
  int inter=0;for(int i:p)inter+=i<=3;
  counts[inter]++;orbits++;
  printf("plane %d %d %d size %zu intersection nonzero %d\n",p[0],p[1],p[2],o.size(),inter);
 }
 printf("A geometry-and-unsigned stabilizer has %zu linear maps, %u plane orbits : ",M.size(),orbits);
 for(auto [k,v]:counts)printf("%d:%u ",k,v);
 puts("");
}
