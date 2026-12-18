#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Edge=pair<int,int>;
constexpr array<int,11>P{1,3,9,27,81,243,729,2187,6561,19683,59049};
using Trap=bitset<243>;
using Layer=array<Trap,512>;
vector<Layer> core;
vector<vector<Edge>> trees();
array<bool,59049> full;
struct Group {int a,b,as,x,l,p;};
bool allows(int a,int b,int h){return h==2||((a!=b)==bool(h));}
vector<array<int,3>> opts(Group G,int root,int pa,int pb,int link,int pend){
 set<array<int,3>> O;
 auto emit=[&](int s,int x){
  for(int t=1;t<=3;t++)if(t!=s)
   for(int a=1;a<=3;a++)if(allows(t,a,pa))
    for(int b=1;b<=3;b++)if(allows(s^t,b,pb))O.insert({a,b,x});
 };
 if(G.x<0)emit(root,0);
 else for(int u=1;u<=3;u++)if(u!=root)
  for(int s=1;s<=3;s++)if(allows(u,s,link))
   for(int x=1;x<=3;x++)if(allows(u^root,x,pend))emit(s,x);
 return {O.begin(),O.end()};
}
void install(){
 auto E=trees();
 assert(E.size()==105);
 for(auto es:E){
  array<vector<pair<int,int>>,10> adj;
  for(int i=0;i<9;i++){
   auto [a,b]=es[i];adj[a].push_back({b,i});adj[b].push_back({a,i});
  }
  Layer A{};
  auto emitAll=[&](auto self,int u,int p,int c)->vector<pair<int,int>>{
   if(u<6)return {{0,(c-1)*P[u]}};
   vector<pair<int,int>> links;for(auto e:adj[u])if(e.first!=p)links.push_back(e);
   assert(links.size()==2);
   vector<pair<int,int>> result;
   for(int x=1;x<=3;x++)if(x!=c){
    int y=x^c;
    for(int a=1;a<=3;a++)for(int b=1;b<=3;b++){
     auto A=self(self,links[0].first,u,a),B=self(self,links[1].first,u,b);
     int f=int(x!=a)<<links[0].second|int(y!=b)<<links[1].second;
     for(auto [i,v]:A)for(auto[j,w]:B)result.push_back({i|j|f,v+w});
    }
   }
   return result;
  };
  auto [v,e]=adj[0][0];
  for(int u=1;u<=3;u++)for(auto[f,t]:emitAll(emitAll,v,0,u))A[f|(int(u!=1)<<e)].set(t/3);
  core.push_back(A);
 }
}
vector<vector<Edge>> trees(){
 vector<vector<Edge>> T{{{0,6},{1,6},{2,6}}};
 for(int j=3;j<6;j++){
  vector<vector<Edge>> N;
  for(auto E:T)for(int i=0;i<E.size();i++){
   auto [a,b]=E[i];auto Q=E;int c=j+4;
   Q[i]={a,c};Q.push_back({b,c});Q.push_back({j,c});N.push_back(Q);
  }
  T=move(N);
 }
 return T;
}
void makeRank(){
 vector<Edge>E;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(pair{a,b}!=Edge{0,1}&&pair{a,b}!=Edge{0,2}&&pair{a,b}!=Edge{1,3}&&pair{a,b}!=Edge{2,3}&&pair{a,b}!=Edge{4,5})E.push_back({a,b});
 for(int v=0;v<59049;v++){
  int q=v,n=0;array<int,10>B{};
  for(auto [a,b]:E){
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
int main(){
 install();makeRank();
 long long bad=0,survive=0;int rows=0,dCount[20]={};
 int ng;
 while(cin>>ng){
  vector<Group> G(ng);
  for(auto&g:G)cin>>g.a>>g.b>>g.as>>g.x>>g.l>>g.p;
  int used=0;vector<int> outside;
  for(auto g:G){used|=1<<g.a|1<<g.b;if(g.x>=0)used|=1<<g.x;}
  for(int i=0;i<10;i++)if(!(used>>i&1))outside.push_back(i);
  assert(ng+outside.size()==6);
  vector<int> L,free;
  vector<pair<int,int>> both;
  vector<int> step;
  for(auto g:G){
   int i=L.size();
   if(g.as){L.push_back(1);L.push_back(0);free.push_back(i+1);}
   else{L.push_back(0);L.push_back(0);free.push_back(i);free.push_back(i+1);both.emplace_back(i,i+1);}
   if(g.x>=0){
    if(!g.l)free.push_back(L.size());L.push_back(g.l);
    if(!g.p)free.push_back(L.size());L.push_back(g.p);
   }
  }
  assert(L.size()==8);int initial=0;for(int d:L)initial+=d;
  map<vector<int>,Trap> memo;
  auto good=[&](vector<int> const&L){
   if(auto it=memo.find(L);it!=memo.end())return it->second;
   array<array<vector<array<int,3>>,4>,4> O;
   int off=0;
   for(int i=0;i<ng;i++){
    auto g=G[i];for(int s=1;s<=3;s++)O[i][s]=opts(g,s,L[off],L[off+1],g.x<0?0:L[off+2],g.x<0?0:L[off+3]);
    off+=g.x<0?2:4;
   }
   Trap R;
   for(int j=0;j<243;j++){
    array<int,6> H{};int q=j;H[0]=1;
    for(int i=1;i<6;i++)H[i]=q%3+1,q/=3;
    int base=0;
    for(int i=0;i<outside.size();i++)base+=(H[i]-1)*P[outside[i]];
    auto run=[&](auto self,int i,int v)->bool{
     if(i==ng)return full[v];
     auto g=G[i];
     for(auto[a,b,x]:O[i][H[outside.size()+i]]){
      int p=v+(a-1)*P[g.a]+(b-1)*P[g.b]+(g.x<0?0:(x-1)*P[g.x]);
      if(self(self,i+1,p))return true;
     }
     return false;
    };
    if(run(run,0,base))R.set(j);
   }
   memo.emplace(L,R);return R;
  };
  Trap B=good(L);
  auto topo=trees();
  auto write=[&](int C,int fixed,int wildcard,vector<int>const&X){
   cout<<"TYPE "<<ng;
   for(auto g:G)cout<<" "<<g.a<<" "<<g.b<<" "<<g.x;
   for(auto[a,b]:topo[C])cout<<" "<<a<<" "<<b;
   for(int i=0;i<9;i++)cout<<" "<<(wildcard>>i&1?2:fixed>>i&1);
   for(int x:X)cout<<" "<<x;
   cout<<endl;
  };
  vector<pair<vector<int>,Trap>> options;
  vector<int> t;
  auto states=[&](auto self,int i)->void{
   if(i==ng){Trap X=good(t);options.push_back({t,X});return;}
   auto g=G[i];
   vector<pair<int,int>> b=g.as?vector<pair<int,int>>{{1,0},{1,2}}:
      vector<pair<int,int>>{{0,0},{1,1},{0,2},{2,0},{2,2}};
   for(auto[a,b]:b){
    t.push_back(a);t.push_back(b);
    if(g.x>=0){
     for(int u:{0,1,2})if((u==1)==bool(g.l))
      for(int v:{0,1,2})if((v==1)==bool(g.p)){
       t.push_back(u);t.push_back(v);self(self,i+1);t.pop_back();t.pop_back();
      }
    }else self(self,i+1);
    t.pop_back();t.pop_back();
   }
  };
  states(states,0);
  for(int C=0;C<core.size();C++)for(int m=0;m<512;m++)if((core[C][m]&B).none()){
   int extra=0;
   for(int i=0;i<9;i++)if(!(m>>i&1)&&(core[C][m|(1<<i)]&B).none())extra|=1<<i;
   for(int F=extra;;F=(F-1)&extra){
    Trap u;
    for(int A=F;;A=(A-1)&F){u|=core[C][m|A];if(!A)break;}
    for(auto &[s,t]:options)if((u&t).none()){
     int ones=popcount(unsigned(m))+count(s.begin(),s.end(),1);
     int longs=popcount(unsigned(F))+count(s.begin(),s.end(),2);
     if(longs||ones>=4)write(C,m,F,s);
    }
    if(!F)break;
   }
  }
 }
}
