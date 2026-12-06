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
 map<int,set<int>> mag;
 map<int,set<array<int,3>>> menus;
 for(int s=0;s<256;s++){
  Four V{};int m=0,k=0;
  for(int j=0;j<4;j++){int z=(s>>(2*j))&3;V[j]=8*z-14;m+=z==1||z==2;k+=V[j];}
  assert(k%4==0);int y=k/4;
  if(m!=int((y+8)%3!=0))continue;
  fw(V);
  array<int,3> t{};
  for(int j=1;j<4;j++){assert(V[j]%8==0);t[j-1]=abs(V[j])/4;mag[y].insert(t[j-1]);}
  sort(t.begin(),t.end());menus[y].insert(t);
 }
 assert((mag[-14]==set<int>{0}));
 assert((mag[-8]==set<int>{6}));
 assert((mag[-2]==set<int>{0,12}));
 map<Four,Cond> constraints;
 auto build=[&](Four A){
  sort(A.begin(),A.end());
  if(constraints.count(A))return &constraints[A];
  Cond& C=constraints[A];
  for(int a:mag[A[0]])for(int b:mag[A[1]])for(int c:mag[A[2]])for(int d:mag[A[3]])for(int s=0;s<8;s++){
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
 map<unsigned,map<R,vector<R>>> lift,lead;
 map<unsigned,vector<R>> bank;
 set<array<Four,16>> seen;
 uint64_t rows=0,reps=0,loc=0,pairs=0,quad=0,good=0,signedgood=0;
 uint64_t viable=0,joints=0,choices=0;
 array<Four,16> Y{};
 while(cin>>Y[0][0]){
  for(int i=0;i<64;i++)if(i)cin>>Y[i/4][i%4];
  rows++;
  auto orig=Y;
  if(!seen.insert(Y).second)continue;
  reps++;
  array<array<uint8_t,52>,16> K{};
  for(int x=0;x<16;x++)for(int j=0;j<4;j++)for(int v:mag[orig[x][j]])K[x][j*13+v]=1;
  set<array<uint8_t,64>> candidates;
  array<Cond*,16> M{};
  unsigned mask=0;
  for(int i=0;i<16;i++){
   bool has=(Y[i][0]+8)%3!=0;
   for(int j=1;j<4;j++)assert(has==((Y[i][j]+8)%3!=0));
   if(has)mask|=1u<<i;
   M[i]=build(Y[i]);
  }
  if(!bank.count(mask)){
   R A{};
   set<R>C;
   function<void(int)> f=[&](int i){
    if(i==16){
     R B=A;fw(B);
     for(auto& x:B)x=(x+64)%3-1;
     fw(B);R AB=B;for(auto& x:AB)x=abs(x);
     C.insert(AB);lift[mask][AB].push_back(B);
     R L=B;
     for(int x=0;x<16;x++)for(int s:{1,-1}){
      R Q=B;for(int a=0;a<16;a++)Q[a]*=s*chi(a,x);
      L=min(L,Q);
     }
     if(L==B)lead[mask][AB].push_back(B);
     return;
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
    int E=0;
    for(int i:{a,b,c,d})for(int z:*B[i])E+=z*z;
    if(E%32||E==0)continue;
    bool ok=true;
    for(int x=0;x<16;x++){
     Four vals{(*B[a])[x],(*B[b])[x],(*B[c])[x],(*B[d])[x]};sort(vals.begin(),vals.end());
     if(!M[x]->good.count(vals)){ok=false;break;}
    }
    if(ok){
     good++;
     array<int,3> ids{b,c,d};
     do{
      auto& L0=lead[mask][*B[a]];auto& L1=lift[mask][*B[ids[0]]];
      auto& L2=lift[mask][*B[ids[1]]];auto& L3=lift[mask][*B[ids[2]]];
      for(const auto& A0:L0)for(const auto& A1:L1)
      for(const auto& A2:L2)for(const auto& A3:L3){
       bool pass=true;
       array<uint8_t,64> p{};
       for(int x=0;x<16;x++){
        int a=A0[x]+A1[x],b=A0[x]-A1[x],c=A2[x]+A3[x],d=A2[x]-A3[x];
        auto v=Four{abs(a+c),abs(b+d),abs(a-c),abs(b-d)};
        for(int j=0;j<4;j++){
         if(v[j]>12||!K[x][j*13+v[j]]){pass=false;break;}
         p[x*4+j]=v[j];
        }
        if(!pass)break;
       }
       if(pass){signedgood++;candidates.insert(p);}
      }
     }while(next_permutation(ids.begin(),ids.end()));
    }
   }
  if(candidates.empty())continue;
  viable++;choices+=candidates.size();
  vector<array<uint8_t,64>> C(candidates.begin(),candidates.end());
  vector<int> energy;
  for(auto &P:C){int E=0;for(int v:P)E+=v*v;assert(E%128==0);energy.push_back(E/64);}
  auto has=[&](int x,int a,int b,int c){
   array<int,3> v{a,b,c};sort(v.begin(),v.end());return menus[orig[x/4][x%4]].count(v);
  };
  for(int j=0;j<(int)C.size();j++) for(int i=0;i<=j;i++){
   bool ok=true;
   for(int x=0;x<64&&ok;x++){
    ok=false;
    for(int v:mag[orig[x/4][x%4]])if(has(x,C[i][x],C[j][x],v)){ok=true;break;}
   }
   if(!ok)continue;
   for(int k=j;k<(int)C.size();k++){
    if(energy[i]+energy[j]+energy[k]!=96)continue;
    bool pass=true;
    for(int x=0;x<64;x++)if(!has(x,C[i][x],C[j][x],C[k][x])){pass=false;break;}
    if(pass){++joints;goto found;}
   }
  }
  found:;

 }

 assert(rows==6384&&reps==6384&&viable==1848&&choices==6552&&joints==0);
 cout<<"viable "<<viable<<" profiles "<<choices<<" joints "<<joints<<"\n";
 cout<<rows<<" "<<reps<<" "<<loc<<" "<<pairs<<" "<<quad<<" "<<good<<" "<<signedgood<<endl;
}
