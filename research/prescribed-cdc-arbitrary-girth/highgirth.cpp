#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <queue>
#include <vector>
using namespace std;
struct Edge {int a,b,type;};
int n,T,S;
vector<Edge>E;
vector<vector<pair<int,int>>>A;
vector<int> markedOut,type;
vector<vector<int>>same;
void refresh(){
 A.assign(n,{});
 markedOut.assign(n,-1);
 for(int i=0;i<E.size();i++){
  auto [a,b,t]=E[i];
  A[a].emplace_back(b,i);A[b].emplace_back(a,i);
  if(t>=0)markedOut[a]=i;
 }
 assert(all_of(A.begin(),A.end(),[](auto &l){return l.size()==3;}));
}
struct Cycle{int ell,id;};
Cycle short_cycle(int maxLen){
 vector<int>dist(n),seen(n,-1),q(n),parent(n),edge(n);
 Cycle z{maxLen+1,-1};
 for(int ignored=0;ignored<E.size();ignored++){
  const auto [a,b,t]=E[ignored];
  int cnt=1,st=0;q[0]=a;seen[a]=ignored;dist[a]=0;
  while(st<cnt&&seen[b]!=ignored){
   int x=q[st++];if(dist[x]>=z.ell-2)continue;
   for(auto [y,e]:A[x])if(e!=ignored&&seen[y]!=ignored){
    seen[y]=ignored;dist[y]=dist[x]+1;
    parent[y]=x;edge[y]=e;q[cnt++]=y;
   }
  }
  if(seen[b]==ignored){
   int named=ignored;
   if(ignored<T){
    int x=b;while(x!=a){if(edge[x]>=T){named=edge[x];break;}x=parent[x];}
   }
   assert(named>=T);
   z={dist[b]+1,named};
   if(z.ell<=3)return z;
  }
 }
 return z;
}
vector<char> forbidden(Edge f,int radius){
 vector<char>m(n,false);vector<int>d(n,-1),q{f.a,f.b};
 d[f.a]=d[f.b]=0;m[f.a]=m[f.b]=true;
 for(int i=0;i<q.size();i++)if(d[q[i]]<radius)
  for(auto [y,e]:A[q[i]])if(!m[y]){m[y]=true;d[y]=d[q[i]]+1;q.push_back(y);}
 return m;
}
int locate(int a,int b,int target){
 auto m=forbidden(E[a],target-1);
 if(b>=0){
  auto q=forbidden(E[b],target-1);
  for(int i=0;i<n;i++)m[i]=m[i]||q[i];
 }
 for(int i:same[E[a].type])if(!m[E[i].a]&&!m[E[i].b])return i;
 return -1;
}
int follow(int i){return markedOut[E[i].b];}
int do_switch(int a,int target){
 int b=locate(a,-1,target);
 if(b<0)return 1;
 int c=locate(a,b,target);
 if(c<0)return 2;
 int e=follow(a);
 while(e!=b&&e!=c&&e!=a)e=follow(e);
 assert(e!=a);
 if(e==c)swap(b,c);
 const int x=E[a].b,y=E[b].b,z=E[c].b;
 E[a].b=y;E[b].b=z;E[c].b=x;
 refresh();
 return 0;
}
int marks(int copies){
 vector<char> seen(E.size(),false);
 int ct=0;
 for(int i=T;i<E.size();i++)if(!seen[i]){
  ct++;int n=0,p=i;
  do{assert(!seen[p]);seen[p]=true;n++;p=follow(p);}while(p!=i);
  assert(n==4*copies);
 }
 return ct;
}
int main(int argc,char **argv){
 int target=atoi(argv[1]),copies=atoi(argv[2]);
 cin>>n>>T>>S;assert(T==n-1);
 E.resize(T+S);same.resize(20);type.assign(n,-1);
 for(int i=0;i<T+S;i++){
  auto& [a,b,t]=E[i];cin>>a>>b;
  if(i<T)t=-1;
  else {cin>>t;same.at(t).push_back(i);type[a]=t;}
 }
 for(int i=T;i<E.size();i++)assert(type[E[i].b]==(E[i].type/4)*4+(E[i].type+1)%4);
 refresh();assert(marks(copies)==5);
 vector<int> count(target+1);
 int ell=0;
 while(true){
  auto [g,i]=short_cycle(target-1);
  if(g>=target)break;
  assert(g>=ell);
  if(g!=ell){cerr<<"current girth "<<g<<"\n";ell=g;}
  if(int err=do_switch(i,target)){cerr<<"too few far edges "<<err<<" copies "<<copies<<endl;return 2;}
  assert(marks(copies)==5);
  count[g]++;
 }
 cout<<"n "<<n<<" edges "<<T+S<<" marks 5 target "<<target<<" actual "<<short_cycle(target+4).ell<<"\n";
 for(int i=3;i<target;i++)cout<<"girth "<<i<<" switches "<<count[i]<<"\n";
 for(int i=T;i<E.size();i++)assert(type[E[i].b]==(E[i].type/4)*4+(E[i].type+1)%4);
 if(argc==4){
  ofstream file(argv[3]);if(!file)return 3;
  file<<n<<" "<<T<<" "<<S<<"\n";
  for(auto [a,b,t]:E)if(t<0)file<<a<<" "<<b<<"\n";else file<<a<<" "<<b<<" "<<t<<"\n";
 }
}
