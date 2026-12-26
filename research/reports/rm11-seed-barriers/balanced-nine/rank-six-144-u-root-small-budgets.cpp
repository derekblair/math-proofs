#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
int dot(unsigned a,unsigned b){return popcount(a&b)&1;}
int main(int argc,char**argv){
 assert(argc==2);int n=atoi(argv[1]);assert(0<n&&n<=12&&n%2==0);
 constexpr int JN=13,inf=10000;
 array<array<array<int,3>,JN>,2>L{};
 for(auto& A:L)for(auto&B:A)B.fill(inf);
 for(int ac=0;ac<2;ac++){
  vector<int> V=ac?vector<int>{-12,-4,4,12}:vector<int>{-8,0,8};
  for(int a:V)for(int b:V)for(int c:V)for(int d:V){
   int j=abs(a+b+c+d)/4,h=(a==0)+(b==0)+(c==0)+(d==0);
   int low=(abs(a)==4)+(abs(b)==4)+(abs(c)==4)+(abs(d)==4);
   int cost=h+2*low,hh=min(2,h);
   L[ac][j][hh]=min(L[ac][j][hh],cost);
  }
 }
 array<array<int,JN>,2> mc{};
 for(int Q=0;Q<2;Q++)for(int j=0;j<JN;j++)mc[Q][j]=*min_element(L[Q][j].begin(),L[Q][j].end());
 vector<U> active;
 for(unsigned i=0;i<(1u<<15);i++){
  array<int,6> col{};int z=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++,z++)if(i>>z&1){col[a]|=1<<b;col[b]|=1<<a;}
  bool good=true;
  for(int a=1;a<64;a++){
   int x=0;for(int j=0;j<6;j++)if(a>>j&1)x^=col[j];
   if(!x){good=false;break;}
  }
  if(!good)continue;
  U q=0;
  for(int a=0;a<64;a++){
   int k=0;
   for(int x=0;x<6;x++)if(a>>x&1)k^=dot(unsigned(a&~((2<<x)-1)),unsigned(col[x]));
   if(k)q|=1ull<<a;
  }
  for(int k=0;k<64;k++){
   U Q=0;
   for(int a=0;a<64;a++)if(((q>>a)&1)^dot(a,k))Q|=1ull<<a;
   if(popcount(Q)==28)Q=~Q;
   assert(popcount(Q)==36);
   active.push_back(Q);
  }
 }
 sort(active.begin(),active.end());active.erase(unique(active.begin(),active.end()),active.end());
 assert(active.size()==888832);
 array<U,64> chi{};
 for(int a=0;a<64;a++)for(int x=0;x<64;x++)if(dot(a,x))chi[a]|=1ull<<x;
 int best=inf,rows=0;
 set<U> masks;
 for(U S,unused;cin>>S>>unused;){
  assert(!unused&&popcount(S)==n);masks.insert(S);rows++;
  int a0=countr_zero(S);
  vector<int> rest;
  U span=1ull<<a0;
  for(U X=S&(S-1);X;X&=X-1){
   int a=countr_zero(X);
   if(span>>a&1)rest.push_back(a);
   else{
    U e=0;for(U T=span;T;T&=T-1)e|=1ull<<(countr_zero(T)^a^a0);
    span|=e;
   }
  }
  for(unsigned s=0;s<(1u<<rest.size());s++){
   U sign=0;for(size_t j=0;j<rest.size();j++)if(s>>j&1)sign|=1ull<<rest[j];
   array<U,JN>A{};
   int c0=0;
   for(int a=0;a<64;a++)A[abs(n-2*popcount(S&(sign^chi[a])))]|=1ull<<a;
   for(int j=0;j<=n;j+=2)c0+=popcount(A[j])*mc[0][j];
   for(auto Q:active){
    int c=c0;
    for(int j=0;j<=n;j+=2)c+=popcount(A[j]&Q)*(mc[1][j]-mc[0][j]);
    if(c>=best||c>=inf)continue;
    array<int,3>d{0,inf,inf};
    for(int q=0;q<2;q++)for(int j=0;j<=n;j+=2){
     int N=popcount(A[j]&(q?Q:~Q));
     for(int l=0;l<N;l++){
      array<int,3> e{inf,inf,inf};
      for(int a=0;a<3;a++)for(int b=0;b<3;b++)
       e[min(2,a+b)]=min(e[min(2,a+b)],d[a]+L[q][j][b]);
      d=e;
     }
    }
    best=min(best,d[2]);
   }
  }
 }
 assert(rows>0);
 cout<<n<<" normalized shapes "<<masks.size()<<" min U defect cost "<<best<<endl;
}
