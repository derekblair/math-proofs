#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <vector>
using namespace std;
struct Node{int t;shared_ptr<Node>a,b;};using Ptr=shared_ptr<Node>;
using Edge=pair<int,int>;
constexpr int P[]={1,3,9,27,81,243,729,2187,6561,19683,59049};
using Bits=bitset<243>;
using Flags=array<Bits,512>;
struct Shape{vector<Edge> E;Flags C;};
vector<Shape> trees;
array<bool,59049> rankFull{};
vector<Ptr> geom(int S){
 if((S&(S-1))==0){int a=0;while((1<<a)!=S)++a;return {make_shared<Node>(Node{a,{},{}})};}
 vector<Ptr> X;
 for(int p=(S-1)&S;p;p=(p-1)&S)if(p&(S&-S)){
  for(auto a:geom(p))for(auto b:geom(S^p))X.push_back(make_shared<Node>(Node{-1,a,b}));
 }
 return X;
}
vector<int> trace(Ptr t,int source,int mask,int &index){
 int e=index++;
 vector<int> A,B;
 if(!t->a){
  for(int h=1;h<=3;h++)if((h!=source)==bool(mask>>e&1))A.push_back((h-1)*P[t->t]);
  return A;
 }
 // Re-evaluate the rooted branch colours independently for each observed flag.
 int child=index,end=0;
 for(int h=1;h<=3;h++)if((h!=source)==bool(mask>>e&1))
  for(int q=1;q<=3;q++)if(q!=h){
   index=child;
   auto L=trace(t->a,q,mask,index),R=trace(t->b,q^h,mask,index);
   end=index;
   for(int a:L)for(int b:R)A.push_back(a+b);
  }
 index=end;return A;
}
void prep(){
 for(auto t:geom(62)){
  Shape S;int n=6;
  auto lab=[&](auto self,Ptr a,int parent)->void{
   int k=a->t<0?n++:a->t;
   S.E.emplace_back(parent,k);
   if(a->t<0){self(self,a->a,k);self(self,a->b,k);}
  };
  lab(lab,t,0);assert(n==10&&S.E.size()==9);
  for(int m=0;m<512;m++){
   int z=0;for(int v:trace(t,1,m,z))S.C[m].set(v/3);
   assert(z==9);
  }
  trees.push_back(move(S));
 }
 assert(trees.size()==105);
 vector<Edge>E;
 vector<Edge>M{{0,1},{0,2},{1,3},{2,3},{4,5}};
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(find(M.begin(),M.end(),Edge{a,b})==M.end())E.push_back({a,b});
 vector<array<int,10>> D;
 for(int z=1;z<1024;z++){
  int x[6]={};for(int i=0;i<5;i++)x[i]=(z>>(2*i))&3;
  array<int,10> row{};
  for(int j=0;j<10;j++){auto[a,b]=E[j];row[j]=(array<int,4>{0,2,1,3})[x[a]^x[b]];}
  D.push_back(row);
 }
 for(int h=0;h<59049;h++){
  int q=h;array<int,10> H{};for(int &a:H)a=q%3+1,q/=3;
  rankFull[h]=none_of(D.begin(),D.end(),[&](auto const&row){
   for(int i=0;i<10;i++)if(row[i]&&row[i]!=H[i])return false;return true;
  });
 }
}
struct G{int a,b,k,x,f,g;};
bool feas(int a,int b,int h){return h>1||bool(h)==(a!=b);}
vector<int> local(G g,int r,array<int,4> L){
 vector<int> z;
 for(int a=1;a<=3;a++)for(int b=1;b<=3;b++){
  for(int x=1;x<=(g.x<0?1:3);x++){
   bool Y=false;
   for(int s=1;s<=3;s++){
    bool via=(g.x<0&&r==s);
    if(g.x>=0)for(int u=1;u<=3;u++)if(u!=r&&feas(u,s,L[2])&&feas(u^r,x,L[3]))via=true;
    if(via)for(int t=1;t<=3;t++)if(t!=s&&feas(t,a,L[0])&&feas(t^s,b,L[1]))Y=true;
   }
   if(Y)z.push_back((a-1)*P[g.a]+(b-1)*P[g.b]+(g.x<0?0:(x-1)*P[g.x]));
  }
 }
 return z;
}
int main(){
 prep();
 int n;
 while(cin>>n){
  vector<G> groups(n);
  for(auto &g:groups)cin>>g.a>>g.b>>g.k>>g.x>>g.f>>g.g;
  vector<int>T;
  for(int i=0;i<10;i++){
   if(none_of(groups.begin(),groups.end(),[&](auto g){return g.a==i||g.b==i||g.x==i;}))T.push_back(i);
  }
  assert(T.size()+n==6);
  array<int,8> baseline{};int ib=0;
  for(auto g:groups){
   baseline[ib++]=g.k;baseline[ib++]=0;
   if(g.x>=0)baseline[ib++]=g.f,baseline[ib++]=g.g;
  }
  assert(ib==8);
  auto accept=[&](array<int,8> X){
   vector<array<vector<int>,4>> O(n);
   int p=0;
   for(int j=0;j<n;j++){
    array<int,4>L{};for(int k=0;k<(groups[j].x<0?2:4);k++)L[k]=X[p++];
    for(int c=1;c<=3;c++)O[j][c]=local(groups[j],c,L);
   }
   Bits A;
   for(int j=0;j<243;j++){
    int q=j;array<int,6> h{};h[0]=1;
    for(int k=1;k<6;k++)h[k]=q%3+1,q/=3;
    int z=0;for(int i=0;i<T.size();i++)z+=(h[i]-1)*P[T[i]];
    auto visit=[&](auto self,int q,int w)->bool{
     if(q==n)return rankFull[w];
     for(int a:O[q][h[T.size()+q]])if(self(self,q+1,w+a))return true;
     return false;
    };
    if(visit(visit,0,z))A.set(j);
   }
   return A;
  };
  Bits baselineOK=accept(baseline);
  vector<vector<int>> fb(105);
  for(int j=0;j<105;j++)for(int i=0;i<512;i++)
    if((baselineOK & trees[j].C[i]).none())fb[j].push_back(i);
  for(int t=0;t<P[8];t++){
   int q=t;array<int,8> X{};for(int &x:X)x=q%3,q/=3;
   int i=0;bool eligible=true;
   for(auto g:groups){
    int a=X[i++],b=X[i++];
    eligible&=g.k?(a==1&&b!=1):((a==1)==(b==1));
    if(g.x>=0){
     eligible&=((X[i]==1)==bool(g.f));++i;
     eligible&=((X[i]==1)==bool(g.g));++i;
    }
   }
   if(!eligible)continue;
   Bits ok=accept(X);
   assert((baselineOK & ~ok).none());
   for(int g=0;g<105;g++)if(!fb[g].empty()){
    set<int> cubes;
    for(int m:fb[g])if((ok & trees[g].C[m]).none()){
     int x=0;for(int i=0;i<9;i++)x+=((m>>i)&1)*P[i];cubes.insert(x);
    }
    // A wildcard can be introduced exactly when both covers are bad.
    for(int p=0;p<9;p++){
     vector<int> add;
     for(int x:cubes)if((x/P[p])%3==0&&cubes.count(x+P[p]))
      add.push_back(x+2*P[p]);
     cubes.insert(add.begin(),add.end());
    }
    for(int x:cubes){
     array<int,9> H{};int q=x;for(int &d:H)d=q%3,q/=3;
     int longN=count(H.begin(),H.end(),2)+count(X.begin(),X.end(),2);
     int shortN=count(H.begin(),H.end(),1)+count(X.begin(),X.end(),1);
     if(!longN&&shortN<4)continue;
     cout<<"TYPE "<<n;
     for(auto A:groups)cout<<" "<<A.a<<" "<<A.b<<" "<<A.x;
     for(auto [a,b]:trees[g].E)cout<<" "<<a<<" "<<b;
     for(int a:H)cout<<" "<<a;for(int a:X)cout<<" "<<a;
     cout<<"\n";
    }
   }
  }
 }
}
