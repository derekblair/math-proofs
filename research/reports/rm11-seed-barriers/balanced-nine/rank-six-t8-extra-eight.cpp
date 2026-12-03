#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using R=array<int,8>;
using Four=array<int,4>;
template<size_t n>void fw(array<int,n>& a){for(unsigned b=1;b<n;b*=2)for(unsigned x=0;x<n;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
struct Cond{array<bool,9> used{};array<array<bool,9>,9> pair{};set<R> good;};
int main(){
 map<int,set<int>> mag,extra;
 for(int s=0;s<256;s++){
  Four V{};int m=0,k=0;
  for(int j=0;j<4;j++){int z=(s>>(2*j))&3;V[j]=8*z-14;m+=z==1||z==2;k+=V[j];}
  assert(k%4==0);int y=k/4;

  fw(V);
  for(int j=1;j<4;j++){
   assert(V[j]%8==0);int x=abs(V[j])/4;
   if((y+8)%3||x%3==0)mag[y].insert(x);else extra[y].insert(x);
  }
 }
 assert((extra[-8]==set<int>{2}));
 assert((extra[-2]==set<int>{4,8}));
 assert((mag[-14]==set<int>{0}));
 assert((mag[-8]==set<int>{6}));
 assert((mag[-2]==set<int>{0,12}));
 map<R,Cond> constraints;
 auto build=[&](R A,int changed){
  if(changed>=0)A[changed]+=100;
  sort(A.begin(),A.end());
  if(constraints.count(A))return &constraints[A];
  Cond& C=constraints[A];
  R W{};
  function<void(int)> f=[&](int i){
   if(i<8){
    for(int x:(A[i]>50?extra[A[i]-100]:mag[A[i]])){W[i]=x;f(i+1);if(x&&i){W[i]=-x;f(i+1);}}
    return;
   }
   R B=W;fw(B);
   for(int& x:B){if(x%8)return;x=abs(x)/8;if(x>8)return;}
   sort(B.begin(),B.end());C.good.insert(B);
  };
  f(0);
  for(auto& W:C.good){
   for(int x:W)C.used[x]=true;
   for(int j=1;j<8;j++)for(int i=0;i<j;i++)C.pair[W[i]][W[j]]=C.pair[W[j]][W[i]]=true;
  }
  return &C;
 };
 map<unsigned,vector<R>> bank;
 set<array<R,8>> seen;
 uint64_t rows=0,reps=0,loc=0,quad=0,good=0;
 array<R,8> Y{};
 while(cin>>Y[0][0]){
  for(int i=0;i<64;i++)if(i)cin>>Y[i/8][i%8];
  rows++;
  for(auto& z:Y)sort(z.begin(),z.end());
  if(!seen.insert(Y).second)continue;
  reps++;
  for(int ext=-1;ext<64;ext++){
   if(ext>=0&&(((Y[ext/8][ext%8]+8)%3)||extra[Y[ext/8][ext%8]].empty()))continue;
  array<Cond*,8> M{};
  unsigned mask=0;
  for(int i=0;i<8;i++){
   bool has=(Y[i][0]+8)%3!=0;
   for(int j=1;j<8;j++)assert(has==((Y[i][j]+8)%3!=0));
   if(has||ext>=0&&ext/8==i)mask|=1u<<i;
   M[i]=build(Y[i],ext>=0&&ext/8==i?ext%8:-1);
  }
  if(!bank.count(mask)){
   R A{};
   set<R>C;
   function<void(int)> f=[&](int i){
    if(i==8){
     R B=A;fw(B);
     for(auto& x:B)x=(x+64)%3-1;
     fw(B);for(auto& x:B)x=abs(x);
     C.insert(B);return;
    }
    if(mask>>i&1)for(int s:{0,1,-1}){A[i]=s;f(i+1);}
    else f(i+1);
   };
   f(0);bank[mask]={C.begin(),C.end()};
  }
  vector<const R*> B;
  for(const auto& a:bank[mask]){
   bool ok=true;for(int i=0;i<8;i++)if(!M[i]->used[a[i]]){ok=false;break;}
   if(ok)B.push_back(&a);
  }
  loc+=B.size();
  vector<vector<bool>> pair(B.size(),vector<bool>(B.size(),true));
  for(int i=0;i<(int)B.size();i++)for(int j=i;j<(int)B.size();j++)
   for(int x=0;x<8;x++)if(!M[x]->pair[(*B[i])[x]][(*B[j])[x]]){pair[i][j]=false;break;}
  array<int,8>T{};
  function<void(int,int)> f=[&](int k,int lo){
   if(k<8){for(int i=lo;i<(int)B.size();i++){bool ok=true;for(int j=0;j<k;j++)if(!pair[T[j]][i]){ok=false;break;}if(ok){T[k]=i;f(k+1,i);}}return;}
   quad++;
   for(int x=0;x<8;x++){
    R W{};for(int i=0;i<8;i++)W[i]=(*B[T[i]])[x];sort(W.begin(),W.end());
    if(!M[x]->good.count(W))return;
   }
   good++;
  };
  f(0,0);
  }
 }

 cout<<rows<<" "<<reps<<" "<<loc<<" "<<quad<<" "<<good<<endl;
}
