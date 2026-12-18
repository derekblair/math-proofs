// Complete independent all-labelled selected-tree enumeration for a single unrestricted shaft.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int Pow[10]={1,3,9,27,81,243,729,2187,6561,19683};
using Edge=pair<int,int>;
using Tree=array<Edge,17>;
using Key=array<int,8>;
vector<Edge> E;
vector<array<int,1024>> relabel;
array<bool,59049> full{};
set<Key> negative;
uint64_t raw=0,orbitCount=0,tests=0;
int cap=0;

void prepare(){
 vector<Edge>M{{0,1},{0,2},{1,3},{2,3},{4,5}};
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(find(M.begin(),M.end(),Edge{a,b})==M.end())E.emplace_back(a,b);
 array<int,6> p{0,1,2,3,4,5};
 do{
  vector<Edge> W;
  for(auto[a,b]:M)W.emplace_back(min(p[a],p[b]),max(p[a],p[b]));
  sort(W.begin(),W.end());if(W!=M)continue;
  array<int,10> F{};
  for(int i=0;i<10;i++){
   auto[a,b]=E[i];F[i]=find(E.begin(),E.end(),Edge{min(p[a],p[b]),max(p[a],p[b])})-E.begin();
  }
  array<int,1024> T{};
  for(int x=0;x<1024;x++){
   int v=0;for(int i=0;i<10;i++)v|=((x>>i)&1)<<F[i];
   T[x]=min(v,v^1023);
  }
  relabel.push_back(T);
 }while(next_permutation(p.begin(),p.end()));
 assert(relabel.size()==16&&E.size()==10);
 for(int v=0;v<59049;v++){
  int q=v,n=0;array<int,10> B{};
  for(auto[a,b]:E){
   int c=q%3+1;q/=3;
   int z=((c<<(2*a))^(c<<(2*b)))&1023;
   while(z){
    int j=bit_width(unsigned(z))-1;
    if(B[j])z^=B[j];else {B[j]=z;n++;break;}
   }
  }
  full[v]=(n==10);
 }
}
void check(Tree const&X){
 ++raw;
 array<array<int,3>,18> adj;array<int,18> degree{};
 for(auto[a,b]:X){adj[a][degree[a]++]=b;adj[b][degree[b]++]=a;}
 array<int,17> order{},which{};int count=0;
 array<array<int,2>,18> kids{};
 auto scan=[&](auto self,int a,int p)->int{
  order[count++]=a;
  if(a<10)return which[a==0?0:a-1]=1<<a,1<<a;
  int n=0,m=0;
  for(int j=0;j<degree[a];j++)if(adj[a][j]!=p){
   int b=adj[a][j];kids[a][n++]=b;m|=self(self,b,a);
  }
  which[a-1]=m;return m;
 };
 // order indices 0..16 name the nodes excluding fixed leaf zero.
 scan(scan,adj[0][0],0);
 assert(count==17);
 for(auto &x:which)x=min(x,x^1023);
 array<int,7> splits{};
 // Node labels 10..17 include the endpoint-child of the leaf-zero edge.
 int i=0;for(int u=10;u<18;u++)if(u!=adj[0][0])splits[i++]=which[u-1];
 assert(i==7);
 sort(splits.begin(),splits.end());
 vector<int> fix{0};
 for(int s=1;s<16;s++){
  array<int,7> R{};
  for(int j=0;j<7;j++)R[j]=relabel[s][splits[j]];
  sort(R.begin(),R.end());
  if(R<splits)return;
  if(R==splits)fix.push_back(s);
 }
 ++orbitCount;
 if(cap&&orbitCount>unsigned(cap))return;

 for(int k=0;k<17;k++){
  int target=order[k];
  int z=which[target-1];
  bool own=true;
  for(int p:fix)if(relabel[p][z]<z){own=false;break;}
  if(!own)continue;
  ++tests;
  array<int,18> hue{};
  hue[order[0]]=1;
  auto visit=[&](auto self,int i,int index)->bool{
   if(i==17)return full[index];
   int u=order[i];
   int lo=u==target?1:hue[u],hi=u==target?3:hue[u];
   for(int h=lo;h<=hi;h++){
    if(u<10){
     if(self(self,i+1,index+(h-1)*Pow[u]))return true;
    }else{
     auto[a,b]=kids[u];
     for(int c=1;c<=3;c++)if(c!=h){
      hue[a]=c;hue[b]=h^c;
      if(self(self,i+1,index))return true;
     }
    }
   }
   return false;
  };
  if(!visit(visit,0,0)){
   Key W{};copy(splits.begin(),splits.end(),W.begin());W[7]=z;
   assert(negative.insert(W).second);
  }
 }
}
void enumerate(Tree&X,int n){
 if(n==10){check(X);return;}
 int bound=2*n-3;
 for(int j=0;j<bound;j++){
  auto[a,b]=X[j];int u=n+8;
  X[j]={a,u};X[bound]={b,u};X[bound+1]={n,u};
  enumerate(X,n+1);X[j]={a,b};
  if(cap&&orbitCount>unsigned(cap))return;
 }
}
int main(int argc,char**argv){
 if(argc>1)cap=atoi(argv[1]);
 prepare();Tree X{};X[0]={0,10};X[1]={1,10};X[2]={2,10};
 enumerate(X,3);
 if(!cap)assert(raw==2027025);
 cout<<"labelled "<<raw<<" untyped representative "<<orbitCount<<" tagged long tested "<<tests<<" no-rank "<<negative.size()<<endl;
 for(auto z:negative){for(int i:z)cout<<i<<" ";cout<<endl;}
}
