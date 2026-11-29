#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
struct Bcycle{V cycle; vector<array<int,17>> matching;};

bool canonical(const V&C,const array<int,3>&sizes){
 int n=C.size();
 array<int,3> p{0,1,2};
 do{
  if(sizes[p[0]]!=sizes[0]||sizes[p[1]]!=sizes[1]||sizes[p[2]]!=sizes[2])continue;
  for(int k=0;k<n;k++)for(int d:{1,-1}){
   for(int j=0;j<n;j++){
    int a=p[C[(k+d*j+n)%n]];
    if(a<C[j])return false;
    if(a>C[j])break;
   }
  }
 }while(next_permutation(p.begin(),p.end()));
 return true;
}
bool rainbow(const V&C){
 int n=C.size();
 for(int k=0;k<n;k++){
  int a=C[k],b=C[(k+1)%n],d=C[(k+2)%n];
  if(a!=b&&a!=d&&b!=d)return true;
 }
 return false;
}
int parity(const V&E,int u,int v){
 auto f=[&](auto&&self,int a,int R)->int{
  if(R==0)return (E[a]>>u)&1;
  int p=0;
  for(int x=R&E[a];x;x&=x-1){
   int z=countr_zero(unsigned(x));
   p^=self(self,z,R^(1<<z));
  }
  return p;
 };
 return f(f,v,((1<<E.size())-1)^(1<<u)^(1<<v));
}
vector<Bcycle> available(V S,const V&R){
 vector<Bcycle> B;int n=R.size(),m=S.size();
 do{
  if(S[1]>S.back())continue;
  bool ok=true;
  for(int j=0;j<m;j++)if(R[S[j]]>>S[(j+1)%m]&1){ok=false;break;}
  if(!ok)continue;
  Bcycle x{S,{}};
  for(int j=0;j<m;j++){
   array<int,17> E{};
   for(int k=1;k<m;k+=2){
    int u=S[(j+k)%m],v=S[(j+k+1)%m];
    E[u]|=1<<v;E[v]|=1<<u;
   }
   x.matching.push_back(E);
  }
  B.push_back(move(x));
 }while(next_permutation(S.begin()+1,S.end()));
 return B;
}
int main(){
 for(auto sz : {array<int,3>{3,3,11},{3,5,9},{3,7,7},{5,5,7}}){
  V C;
  for(int i=0;i<3;i++)C.insert(C.end(),sz[i],i);
  int n=C.size();V R(n);
  for(int i=0;i<n;i++)R[i]=(1<<((i+1)%n))|(1<<((i+n-1)%n));
  unsigned words=0,plain=0,canon=0,graphs=0,fail=0,good=0;
  int minhit=100000;
  do{
   words++;
   bool bad=false;
   for(int i=0;i<n;i++)if(C[i]==C[(i+1)%n]&&sz[C[i]]==3){bad=true;break;}
   if(bad||rainbow(C))continue;
   plain++;
   if(!canonical(C,sz))continue;
   canon++;
   V S[3];
   for(int j=0;j<n;j++)S[C[j]].push_back(j);
   auto A=available(S[0],R),B=available(S[1],R),D=available(S[2],R);
   for(auto const&a:A)for(auto const&b:B)for(auto const&d:D){
    graphs++;
    array<const Bcycle*,3>x{&a,&b,&d};
    int h=0;
    for(int u=0;u<n&&!h;u++){
     int v=(u+1)%n,p=C[u],q=C[v];if(p==q)continue;int r=3-p-q;
     int l=find(x[p]->cycle.begin(),x[p]->cycle.end(),u)-x[p]->cycle.begin();
     int k=find(x[q]->cycle.begin(),x[q]->cycle.end(),v)-x[q]->cycle.begin();
     for(auto&m:x[r]->matching){
      V E=R;
      for(int i=0;i<n;i++)E[i]|=x[p]->matching[l][i]|x[q]->matching[k][i]|m[i];
      h+=1-parity(E,u,v);if(h)break;
     }
    }
    if(h==0){
     fail++;if(fail<=2){cout<<"ALL ODD ";for(int c:C)cout<<c;for(auto z:x){cout<<" [";for(int u:z->cycle)cout<<u<<",";cout<<"]";}cout<<endl;}
    }else{good++; minhit=min(minhit,h);}
   }
  }while(next_permutation(C.begin(),C.end()));
  cout<<sz[0]<<","<<sz[1]<<","<<sz[2]<<" words "<<words<<" no-rainbow triangle-compatible "<<plain<<" classes "<<canon<<" graphs "<<graphs<<" found "<<good<<" all-odd "<<fail<<" first-witness-flag "<<(graphs?minhit:-1)<<endl;
 }
}
