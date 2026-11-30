#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using V=vector<int>;
using U=uint16_t;
using M=array<int,4>;
using Tab=array<vector<U>,9>;
int z,n;
const array<array<int,2>,6> pp={{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
const array<M,3> mc={{{0,1,2,3},{0,2,1,3},{0,3,1,2}}};
struct Frame{int n,marks,mask,swap;V blue;};
map<int,Frame> one,two;
void pr(const Frame&a){
 cout<<"n "<<a.n<<" markmask "<<a.marks<<" support "<<a.mask<<" swap "<<a.swap<<" blue";
 for(int v:a.blue)cout<<" "<<v;cout<<"\n";
}
bool compat(int a,int b) {
 if((a&b&63)!=1)return false;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)
  if(i!=j&&(a>>(i+6)&1)&&(b>>(j+6)&1))return false;
 return true;
}
Tab table(int n,const V&B){
 V A(n);auto edge=[&](int x,int y){assert(!(A[x]>>y&1));A[x]|=1<<y;A[y]|=1<<x;};
 for(int i=0;i<n-1;i++){edge(i,i+1);edge(B[i],B[i+1]);}
 int F=(1<<n)-1;
 M p={0,n-1,B.front(),B.back()};
 Tab T;for(auto&r:T)r.resize(1<<(n-1));
 auto em=[](int a,int b){return abs(a-b)==1?1<<min(a,b):0;};
 auto add=[&](int t,int m){if(T[t][m]<2)T[t][m]++;};
 auto path=[&](auto&&self,int u,int v,int a,int marks,int which)->void{
  if(!a){if((A[u]>>v)&1)add(which,marks|em(u,v));return;}
  for(int b=A[u]&a;b;b&=b-1){
   int x=__builtin_ctz(b);self(self,x,v,a^(1<<x),marks|em(u,x),which);
  }
 };
 for(int i=0;i<6;i++){
  int a=p[pp[i][0]],b=p[pp[i][1]];
  path(path,a,b,F^(1<<a)^(1<<b),0,i);
 }
 for(int i=0;i<3;i++){
  int a=p[mc[i][0]],b=p[mc[i][1]],c=p[mc[i][2]],d=p[mc[i][3]];
  auto first=[&](auto&&self,int u,int available,int mark)->void{
   if((A[u]>>b)&1)path(path,c,d,available,mark|em(u,b),i+6);
   for(int r=A[u]&available;r;r&=r-1){
    int x=__builtin_ctz(r);self(self,x,available^(1<<x),mark|em(u,x));
   }
  };
  first(first,a,F^(1<<a)^(1<<b)^(1<<c)^(1<<d),0);
 }
 for(auto&r:T)
  for(int b=0;b<n-1;b++)
   for(int m=0;m<1<<(n-1);m++)if(!(m>>b&1))
    r[m]=min<int>(2,r[m]+r[m|(1<<b)]);
 return T;
}
int main(int argc,char **argv){
 const int N=atoi(argv[1]);
 for(int n=5;n<=N;n++){
  V B(n);iota(B.begin(),B.end(),0);
  uint64_t graphs=0,frames=0;
  do{
   if(B.front()==0||B.back()==n-1||B.front()>B.back())continue;
   if(B.front()==n-1||B.back()==0)continue;
   bool good=true;for(int i=0;i<n-1;i++)if(abs(B[i]-B[i+1])==1)good=false;
   if(!good)continue;
   auto T=table(n,B);graphs++;
   for(int m=1;m<1<<(n-1);m++)if(T[0][m]==1&&!(m&(m<<1))){
    int k=__builtin_popcount(m);
    if(k>2)continue;
    int mask=0;for(int t=0;t<9;t++)if(T[t][m])mask|=1<<t;
    // Also account for either relabeling of the two red and two blue ports.
    for(int swapped=0;swapped<4;swapped++){
     M π={0,1,2,3};
     if(swapped&1)swap(π[0],π[1]);
     if(swapped&2)swap(π[2],π[3]);
     int s=1;
     for(int i=1;i<6;i++)if(mask>>i&1){
      auto u=pp[i];u={π[u[0]],π[u[1]]};sort(u.begin(),u.end());
      int j=find(pp.begin(),pp.end(),u)-pp.begin();assert(j<6);
      s|=1<<j;
     }
     if(mask>>6&1)s|=1<<6;
     for(int i=7;i<9;i++)if(mask>>i&1)
      s|=1<<((__builtin_popcount(swapped)==1)?15-i:i);
     Frame F{n,m,s,swapped,B};
     auto &l=k==1?one:two,&r=k==1?two:one;
     if(l.count(s))continue;
     ++frames;
     for(const auto &[u,g]:r)if(compat(s,u)){
      cout<<"POSSIBLE relative swap "<<swapped<<"\n";
      pr(F);pr(g);
      return 0;
     }
     l.emplace(s,F);
    }
   }
  }while(next_permutation(B.begin(),B.end()));
  cout<<n<<" graphs "<<graphs<<" new signatures "<<frames<<" cumulative "<<one.size()<<" "<<two.size()<<endl;
 }
 for(auto const&[k,v]:one){cout<<"ONE ";pr(v);}
 for(auto const&[k,v]:two){cout<<"TWO ";pr(v);}
}
