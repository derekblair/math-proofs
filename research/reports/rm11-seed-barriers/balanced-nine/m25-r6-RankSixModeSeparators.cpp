// Exact finite separating inequalities for a five-moment sum.
// No assumption of attainability is made if no separator is found.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using V=std::array<int,128>;
using Vec=std::array<int,5>;
int C(int x,int y){return std::popcount(unsigned(x&y))&1?-1:1;}
int S(int v){for(int t:{6,-2,-10,-18}){if(v==t)return 1;if(v==-t)return -1;}return 0;}
int dot(const Vec& a,const Vec& b){int z=0;for(int i=0;i<5;i++)z+=a[i]*b[i];return z;}
int main(int ac,char**av){
 assert(ac==4);
 int K=std::stoi(av[1]);std::ifstream f(av[2]),jobs(av[3]);assert(f&&jobs);
 V F{},A{};std::string rep;assert(bool(f>>rep)&&rep=="rep");
 for(int i=0;i<64;i++)assert(bool(f>>F[i]));
 for(int i=64;i<128;i++)F[i]=F[i&63];
 for(int i=0;i<64;i++)assert(bool(f>>A[i]));
 for(int y=0;y<128;y++){int t=0;for(int x=0;x<128;x++)t+=C(x,y)*F[x];assert(t==A[y]);}
 std::vector<Vec> forms;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int a=1;a<=8;a++)
  for(int b=-8;b<=8;b++)if(b&&std::gcd(a,b)==1){Vec w{};w[i]=a;w[j]=b;forms.push_back(w);}
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++)
  for(int a=1;a<=3;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++)
   if(b&&c&&std::gcd(std::gcd(a,b),c)==1){Vec w{};w[i]=a;w[j]=b;w[k]=c;forms.push_back(w);}
 int q,z,h,p,a,q0,z0,h0,p0,a0,count,seen=0,closed=0;
 while(jobs>>q>>z>>h>>p>>a>>q0>>z0>>h0>>p0>>a0>>count){
  assert(q==q0&&z==z0&&h==h0&&p==p0&&a==a0&&0<z&&z<128&&0<=h&&h<=1);
  int e=1-2*h,n=K-p,b=q-a,c0=p-a,c1=n-b;
  Vec target{64*p,64*n,8*p,64*c0,64*c1};
  std::array<std::vector<Vec>,64> rows;int l=0;
  for(int y=0;y<128;y++)if(y<(y^z)){
   int ay=A[y],by=A[y^z],fa=(ay+e*by)/2,fb=(ay-e*by)/2,pos0=0,neg0=0,pos1=0,neg1=0;
   for(int x=0;x<128;x++)if(F[x]){
    int s=F[x]*C(x,y);
    if(C(x,z)==e){if(s>0)pos0++;else neg0++;}
    else{if(s>0)pos1++;else neg1++;}
   }
   for(int j=std::max(0,c0-neg0);j<=a+std::min(c0,pos0);j++)
    for(int k=std::max(0,c1-neg1);k<=b+std::min(c1,pos1);k++){
     int c=2*j-p,d=2*k-n,s=S(ay-3*(c+d));
     if(s&&S(by-3*e*(c-d))==e*s)rows[l].push_back({c*c,d*d,s*c,fa*c,fb*d});
    }
   assert(!rows[l].empty());auto& v=rows[l++];
   std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
  }
  assert(l==64);seen++;
  for(const auto&w:forms){
   int lo=0,hi=0,t=dot(w,target);
   for(const auto& row:rows){
    int a=1000000,b=-1000000;
    for(const auto&v:row){int x=dot(w,v);a=std::min(a,x);b=std::max(b,x);}
    lo+=a;hi+=b;
   }
   if(t<lo||hi<t){
    std::cout<<"separate "<<K<<' '<<q<<' '<<z<<' '<<h<<' '<<p<<' '<<a;
    for(int t:w)std::cout<<' '<<t;
    std::cout<<' '<<lo<<' '<<t<<' '<<hi<<'\n';closed++;break;
   }
  }
 }
 assert(jobs.eof());
 std::cerr<<"K "<<K<<" modes "<<seen<<" separators "<<closed<<" forms "<<forms.size()<<'\n';
}
