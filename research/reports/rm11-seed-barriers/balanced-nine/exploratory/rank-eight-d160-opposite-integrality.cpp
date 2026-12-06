#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using U=uint64_t;
using Row=std::array<int,64>;
using Domains=std::array<unsigned,64>;
int cardinal{},energy{},coeffCap{};
bool useOdd{};
U oddTarget{};
std::array<Row,64> occupation{};
std::array<U,64> plusM{},minusM{};
std::array<U,5> nodes{};
U integral{},admissible{};
Row first{};
int parity(U x){return std::popcount(x)&1;}
void hadamard(Row &x){
 for(int h=1;h<64;h*=2)for(int i=0;i<64;++i)if(!(i&h)){
  const int a=x[i],b=x[i^h];x[i]=a+b;x[i^h]=a-b;
 }
}
void visit(int level,const Domains& dom){
 ++nodes[level];
 int lo=0,hi=0,elo=0,ehi=0;
 for(int i=0;i<64;++i){
  int a=3,b=0,c=10,d=0;
  for(unsigned m=dom[i];m;m&=m-1){
   const int k=std::countr_zero(m),v=k-3,o=occupation[i][k];
   a=std::min(a,o);b=std::max(b,o);c=std::min(c,v*v);d=std::max(d,v*v);
  }
  lo+=a;hi+=b;elo+=c;ehi+=d;
 }
 if(lo>cardinal||hi<cardinal||elo>energy||ehi<energy)return;
 if(level==4){
  Row v;
  for(int i=0;i<64;++i){assert(std::has_single_bit(dom[i]));v[i]=std::countr_zero(dom[i])-3;}
  Row w=v;
  hadamard(w);
  for(int q:w)assert(q%16==0);
  ++integral;
  if(coeffCap>=0&&std::any_of(w.begin(),w.end(),[](int x){return std::abs(x)>16*coeffCap;}))return;
  if(useOdd){
   U odd=0;for(int j=0;j<64;++j)odd|=U((w[j]/16)&1)<<j;
   if(odd!=oddTarget)return;
  }
  if(!admissible)first=v;
  ++admissible;
  return;
 }
 const int bit=1<<level;
 unsigned oneMask=0;
 for(int k=0;k<7;++k)if(((k+13)&bit)!=0)oneMask|=1u<<k;
 U available=0;
 std::array<U,4> planes{};
 for(int i=0;i<64;++i){
  const bool z=dom[i]&~oneMask,o=dom[i]&oneMask;
  assert(z||o);
  const U b=U(1)<<i;
  if(z&&o)available|=b;
  if(o&&!z)planes[level]|=b;
  const int v=(std::countr_zero(dom[i])+13)&(bit-1);
  for(int j=0;j<level;++j)if((v>>j)&1)planes[j]|=b;
 }
 std::array<U,64> eqs{};
 std::array<int,64> rhs{};
 U pivots=0;
 for(unsigned m=0;m<64;++m){
  const int degree=std::popcount(m);
  if(degree<level+(useOdd?2:3))continue;
  const U p=plusM[m],n=minusM[m];
  int v=0;
  for(int j=0;j<=level;++j)v+=(std::popcount(p&planes[j])-std::popcount(n&planes[j]))*(1<<j);
  if(useOdd){
   int supers=0;
   for(U q=oddTarget;q;q&=q-1){
    const unsigned x=std::countr_zero(q);
    supers+=(x&m)==m;
   }
   v-=((degree&1)?-1:1)*(1<<(degree-2))*supers;
  }
  assert(v%bit==0);
  int b=(v/bit)&1;
  U r=(p|n)&available;
  while(r){
   const int j=63-std::countl_zero(r);
   if(!eqs[j]){eqs[j]=r;rhs[j]=b;pivots|=U(1)<<j;break;}
   r^=eqs[j];b^=rhs[j];
  }
  if(!r&&b)return;
 }
 const U free=available&~pivots;
 for(U set=free;;set=(set-1)&free){
  U choice=set;
  for(U q=pivots;q;q&=q-1){
   const int k=std::countr_zero(q);
   choice|=U(parity(eqs[k]&choice)^rhs[k])<<k;
  }
  Domains next=dom;
  for(U q=available;q;q&=q-1){
   const int i=std::countr_zero(q);
   next[i]&=(choice>>i&1)?oneMask:~oneMask;
  }
  visit(level+1,next);
  if(!set)break;
 }
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 for(unsigned m=0;m<64;++m)for(unsigned x=m;;x=(x-1)&m){
  (parity(m^x)?minusM[m]:plusM[m])|=U(1)<<x;if(!x)break;
 }
 while(std::cin>>cardinal>>energy>>coeffCap){
  if(coeffCap==-2){std::cin>>oddTarget;useOdd=true;coeffCap=-1;}else useOdd=false;
  Domains dom{};
  nodes.fill(0);integral=admissible=0;
  constexpr int palette[]={6,-2,-10,-18};
  for(int i=0;i<64;++i){
   int m,s;std::cin>>m>>s;assert(s==1||s==-1);
   for(int a:palette)for(int b:palette)if(a+b==2*m){
    const int k=3+s*(a-b)/8,o=(a%3!=0)+(b%3!=0);
    assert(k>=0&&k<7);
    if(dom[i]>>k&1)assert(occupation[i][k]==o);
    dom[i]|=1u<<k;occupation[i][k]=o;
   }
   assert(dom[i]);
  }
  visit(0,dom);
  for(auto n:nodes)std::cout<<n<<' ';
  std::cout<<"integer="<<integral<<" admissible="<<admissible<<'\n';
  if(admissible){
   std::cout<<"FIRST";for(int v:first)std::cout<<' '<<v;std::cout<<'\n';
  }
  std::cout.flush();
 }
}
