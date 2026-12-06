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
using Four=array<int,4>;
using R=array<int,16>;
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))%2);}
template<size_t n>void fw(array<int,n>& a){for(unsigned b=1;b<n;b*=2)for(unsigned x=0;x<n;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
struct Cond{array<bool,17> used{};array<array<bool,17>,17> pair{};set<Four> good;};
int main(){
 map<int,set<int>> mag,extra;
 map<pair<int,int>,int> price;
 for(int s=0;s<256;s++){
  Four V{};int m=0,k=0;
  for(int j=0;j<4;j++){int z=(s>>(2*j))&3;V[j]=8*z-14;m+=z==1||z==2;k+=V[j];}
  assert(k%4==0);int y=k/4;

  fw(V);
  for(int j=1;j<4;j++){
   assert(V[j]%8==0);int x=abs(V[j])/4;
   if((y+8)%3||x%3==0)mag[y].insert(x);else extra[y].insert(x);
   auto k=pair{y,x};int p=m-int((y+8)%3!=0);
   assert(p>=0);
   if(!price.count(k)||price[k]>p)price[k]=p;
  }
 }
 assert((extra[-8]==set<int>{2}));
 assert((extra[-2]==set<int>{4,8}));
 assert((mag[-14]==set<int>{0}));
 assert((mag[-8]==set<int>{6}));
 assert((mag[-2]==set<int>{0,12}));
 map<Four,Cond> constraints;
 auto build=[&](Four A,int changed){
  if(changed>=0)A[changed]+=100;
  sort(A.begin(),A.end());
  if(constraints.count(A))return &constraints[A];
  Cond& C=constraints[A];
  auto options=[&](int y)->set<int>&{return y>50?extra[y-100]:mag[y];};
  for(int a:options(A[0]))for(int b:options(A[1]))for(int c:options(A[2]))for(int d:options(A[3]))for(int s=0;s<8;s++){
   Four W{a,b,c,d};
   for(int i=1;i<4;i++)if(s>>(i-1)&1)W[i]*=-1;
   fw(W);bool ok=true;
   for(int& x:W){if(x%4){ok=false;break;}x=abs(x)/4;}
   if(!ok)continue;
   sort(W.begin(),W.end());C.good.insert(W);
  }
  for(Four w:C.good){
   for(auto x:w){assert(x<17);C.used[x]=true;}
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)C.pair[w[i]][w[j]]=C.pair[w[j]][w[i]]=true;
  }
  return &C;
 };
 map<unsigned,map<R,vector<R>>> lift;
 map<unsigned,vector<R>> bank;
 set<array<Four,16>> seen;
 uint64_t rows=0,reps=0,loc=0,pairs=0,quad=0,good=0,signedgood=0;
 map<vector<int>,int> siggood;
 array<Four,16> Y{};
 while(cin>>Y[0][0]){
  for(int i=0;i<64;i++)if(i)cin>>Y[i/4][i%4];
  rows++;
  auto orig=Y;
  if(!seen.insert(Y).second)continue;
  reps++;
  for(int ext=-1;ext<64;ext++){
   if(ext>=0&&(((Y[ext/4][ext%4]+8)%3)||extra[Y[ext/4][ext%4]].empty()))continue;
  array<Cond*,16> M{};
  unsigned mask=0;
  for(int i=0;i<16;i++){
   bool has=(Y[i][0]+8)%3!=0;
   for(int j=1;j<4;j++)assert(has==((Y[i][j]+8)%3!=0));
   if(has||ext>=0&&ext/4==i)mask|=1u<<i;
   M[i]=build(Y[i],ext>=0&&ext/4==i?ext%4:-1);
  }
  if(!bank.count(mask)){
   R A{};
   set<R>C;
   function<void(int)> f=[&](int i){
    if(i==16){
     R B=A;fw(B);
     for(auto& x:B)x=(x+64)%3-1;
     fw(B);R AB=B;for(auto& x:AB)x=abs(x);
     C.insert(AB);lift[mask][AB].push_back(B);return;
    }
    if(mask>>i&1)for(int s:{0,1,-1}){A[i]=s;f(i+1);}
    else f(i+1);
   };
   f(0);bank[mask]={C.begin(),C.end()};
  }
  vector<const R*> B;
  for(const auto& a:bank[mask]){
   bool ok=true;for(int i=0;i<16;i++)if(!M[i]->used[a[i]]){ok=false;break;}
   if(ok)B.push_back(&a);
  }
  loc+=B.size();
  vector<vector<int>> adj(B.size());
  for(int j=0;j<(int)B.size();j++)for(int i=0;i<=j;i++){
   bool ok=true;
   for(int x=0;x<16;x++)if(!M[x]->pair[(*B[i])[x]][(*B[j])[x]]){ok=false;break;}
   if(ok){adj[i].push_back(j);pairs++;}
  }
  auto edge=[&](int i,int j){return binary_search(adj[i].begin(),adj[i].end(),j);};
  for(int a=0;a<(int)B.size();a++)for(int b:adj[a])for(int c:adj[b])if(edge(a,c))
   for(int d:adj[c])if(edge(a,d)&&edge(b,d)){
    quad++;
    bool ok=true;
    for(int x=0;x<16;x++){
     Four vals{(*B[a])[x],(*B[b])[x],(*B[c])[x],(*B[d])[x]};sort(vals.begin(),vals.end());
     if(!M[x]->good.count(vals)){ok=false;break;}
    }
    if(ok){
     good++;
     array<int,4> ids{a,b,c,d};
     do{
      for(const auto& A0:lift[mask][*B[ids[0]]])for(const auto& A1:lift[mask][*B[ids[1]]])
      for(const auto& A2:lift[mask][*B[ids[2]]])for(const auto& A3:lift[mask][*B[ids[3]]]){
       bool pass=true;int E=0,cost=0;
       vector<int> count(7);
       for(int x=0;x<16&&pass;x++){
        Four W{A0[x],A1[x],A2[x],A3[x]};fw(W);
        for(int j=0;j<4;j++){
         int v=abs(W[j]);
         auto& z=(4*x+j==ext?extra:mag)[orig[x][j]];
         if(!z.count(v)){pass=false;break;}
         cost+=price.at({orig[x][j],v});
         if(cost>4){pass=false;break;}
         E+=v*v;
         count[v/2]++;
        }
       }
       if(pass&&E%128==0){
        signedgood++;count.push_back(E/64);siggood[count]++;
        break;
       }
      }
     }while(next_permutation(ids.begin(),ids.end()));
    }
   }
  }
 }

 cout<<rows<<" "<<reps<<" "<<loc<<" "<<pairs<<" "<<quad<<" "<<good<<" "<<signedgood<<endl;
 for(auto [k,n]:siggood){for(auto a:k)cout<<a<<" ";cout<<n<<endl;}
}
