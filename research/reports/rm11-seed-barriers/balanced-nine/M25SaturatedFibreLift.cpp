#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Row=array<int,32>;
void H(Row &a){for(int b=1;b<32;b*=2)for(int y=0;y<32;y++)if(!(b&y)){int x=a[y],z=a[y|b];a[y]=x+z;a[y|b]=x-z;}}
int main(){
 string rep;cin>>rep;assert(rep=="rep");
 Row F{},A{},T{},base{};
 for(int &x:F)cin>>x;
 for(int &x:A)cin>>x;
 long long cross=0;
 vector<int> zeros;
 for(int y=0;y<32;y++){
  int a=A[y];
  if(!a){zeros.push_back(y);continue;}
  vector<int> ts;
  for(int b:{6,-2,-10,-18,-6,2,10,18})
   if((a-b)%3==0)ts.push_back((a-b)/3);
  assert(!ts.empty());
  sort(ts.begin(),ts.end(),[&](int x,int z){return a*x<a*z;});
  assert(ts.size()==1||a*ts[0]<a*ts[1]);
  T[y]=ts[0];cross+=a*T[y];
 }
 assert(cross==128*18&&zeros.size()==12);
 base=T;H(base);
 long long scanned=0,profiles=0;
 auto go=[&](auto self,int i,Row cur)->void{
  if(i==(int)zeros.size()){
   ++scanned;
   int sum=0;
   for(int x=0;x<32;x++){
    if(cur[x]%32)return;
    int c=cur[x]/32;
    if(c*F[x]<0||abs(c)>4||(!F[x]&&c!=0))return;
    sum+=abs(c);
   }
   if(sum==18)++profiles;
   return;
  }
  const int y=zeros[i];
  for(int t:{-6,-2,2,6}){
   Row next=cur;
   for(int x=0;x<32;x++)
    next[x]+=__builtin_parity(unsigned(x&y))?-t:t;
   self(self,i+1,next);
  }
 };
 go(go,0,base);
 assert(scanned==(1<<24));
 cout<<"forced cross "<<cross<<" zero modes "<<zeros.size()
     <<" transforms "<<scanned<<" feasible projected profiles "<<profiles<<"\n";
}
