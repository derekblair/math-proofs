#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=unsigned;using V=vector<int>;
struct DS{
 array<int,40> p;
 DS(){iota(p.begin(),p.end(),0);}
 int root(int x){return p[x]==x?x:p[x]=root(p[x]);}
 bool link(int x,int y){x=root(x);y=root(y);if(x==y)return false;p[x]=y;return true;}
};
struct Core{
 int n;
 vector<vector<U>> groups;
 Core(int n):n(n),groups(n+1){
  for(U S=1;S<(1u<<n);S++){U T;if(seams(S,T))groups[popcount(S)].push_back(S);}
 }
 bool seams(U S,U& rm)const{
  rm=0;
  while(S){
   int i=countr_zero(S);S^=1u<<i;
   if(!(S>>(i+1)&1u))return false;
   rm|=1u<<i;S^=1u<<(i+1);
  }
  return true;
 }
 int find_cover(const V&p){
  for(int k=2;k<=n;k+=2)for(U s:groups[k]){
   U image=0;
   for(U t=s;t;t&=t-1)image|=1u<<p[countr_zero(t)];
   U rm1,rm2;if(!seams(image,rm2))continue;
   seams(s,rm1);
   DS d;
   for(int i=0;i<n-1;i++){
    if(!(rm1>>i&1))d.link(i,i+1);
    if(!(rm2>>i&1))d.link(n+i,n+i+1);
   }
   bool forest=true;
   for(U h=s;h;h&=h-1){
    int i=countr_zero(h);if(!d.link(i,n+p[i])){forest=false;break;}
   }
   if(forest)return k;
  }
  return 0;
 }
};
int main(int argc,char**argv){
 int nmax=argc>1?stoi(argv[1]):8,random=argc>2?stoi(argv[2]):0;
 if(nmax<2||nmax>20)return 2;
 mt19937 gen(100270);
 for(int n=2;n<=nmax;n++){
  Core T(n);V p(n);iota(p.begin(),p.end(),0);
  vector<unsigned long long> hist(n+1);unsigned long long runs=0;
  do{
    if(random)shuffle(p.begin(),p.end(),gen);
    int k=T.find_cover(p);++hist[k];++runs;
    if(!k){cout<<"FAILURE n="<<n<<":";for(int i:p)cout<<" "<<i;cout<<endl;return 1;}
    if(random&&runs>=static_cast<unsigned>(random))break;
  }while(random||next_permutation(p.begin(),p.end()));
  cout<<n<<" "<<runs<<":";
  for(int k=0;k<=n;k+=2)if(hist[k])cout<<" "<<k<<"="<<hist[k];
  cout<<endl;
 }
}
