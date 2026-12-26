// Literal integer/rank check of each signed raw pin, one residue stream at a time.
// Duplicates are checked separately by the signed orbit coverage verifier.
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <string_view>
using V=std::array<int,128>;
int C(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
void H(V& a){for(int b=1;b<128;b*=2)for(int x=0;x<128;x++)if(!(x&b)){
 int p=a[x],q=a[x|b];a[x]=p+q;a[x|b]=p-q;}}
int S(int a){ for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0; }
int integer(std::string_view& s){
 while(!s.empty()&&s.front()==' ')s.remove_prefix(1);
 int x=0;auto [p,e]=std::from_chars(s.data(),s.data()+s.size(),x);
 assert(e==std::errc{});s.remove_prefix(p-s.data());return x;
}
int main(int ac,char**av){
 assert(ac==4);int k=std::atoi(av[2]),q=std::atoi(av[3]);assert(k>0&&k<=18&&q>=0&&q<=18-k);
 std::ifstream file(av[1]);std::string label,text;V F{},A{};assert(bool(file>>label)&&label=="rep");
 for(int i=0;i<64;i++){assert(bool(file>>F[i])&&std::abs(F[i])<=1);F[i+64]=F[i];}
 for(int i=0;i<64;i++)assert(bool(file>>A[i]));
 V f=F;H(f);assert(f==A);
 int tx=0;for(int i=0;i<7;i++)if((A[1<<i]-A[0])&2)tx^=1<<i;
 std::array<std::array<int,2>,128>Z{};
 for(int z=1;z<128;z++)for(int h=0;h<2;h++)for(int x=0;x<128;x++)
  if(!F[x]&&C(x,z)!=1-2*h)++Z[z][h];
 int count=0,trans=0;bool sealed=false;
 while(std::getline(std::cin,text)){
  assert(!sealed);std::string_view t(text);
  if(t.starts_with("terminal ")){
   t.remove_prefix(9);for(int j=0;j<5;j++)assert(integer(t)==0);
   assert(integer(t)==count&&integer(t)==count&&t.empty());sealed=true;continue;
  }
  assert(t.starts_with("pin "));t.remove_prefix(4);
  assert(integer(t)==k);int z=integer(t),h=integer(t);
  assert(1<=z&&z<128&&(h==0||h==1));
  V v{};int xsum=0,qseen=0,last=-1,nonzeroOther=0;
  for(int i=0;i<k;i++){
   int x=integer(t);assert(!t.empty()&&t.front()==':');t.remove_prefix(1);
   int s=integer(t);assert(last<x&&x<128&&(s==1||s==-1)&&(F[x]==0||F[x]==s));
   v[x]=s;last=x;xsum^=x;qseen+=!F[x];nonzeroOther+=F[x]&&C(x,z)!=1-2*h;
  }
  assert(t.empty()&&xsum==tx&&qseen==q&&Z[z][h]-nonzeroOther>=2*k-18+4*q);
  V w=v,bits{};H(w);
  for(int y=0;y<128;y++){w[y]=S(A[y]-3*w[y]);assert(w[y]);bits[y]=w[y]<0;}
  for(int b=1;b<128;b*=2)for(int x=0;x<128;x++)if(x&b)bits[x]^=bits[x^b];
  for(unsigned x=0;x<128;x++)if(std::popcount(x)>2)assert(!bits[x]);
  H(w);
  for(int x=0;x<128;x++){
   assert(std::abs(w[x])==(C(x,z)==1-2*h?16:0));
   assert(!w[x]||!v[x]||w[x]==16*v[x]);
  }
  count++;trans+=z>=64;
 }
 assert(sealed);
 std::cout<<"residue 0/1 quota "<<q<<" exact direct pins "<<count<<"\n";
 std::cout<<"quotient-rank-six full frequency checks "<<count<<"; interior "<<count-trans<<" transverse "<<trans<<"\n";
}
