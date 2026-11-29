#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using Z=__int128_t;
struct T{int a,b;vector<Z> c;};
struct C{int n; vector<pair<int,int>> pairs;vector<T> t[2];};
struct P{int n=0;vector<T> t[2];} zero;
Z fact[32];int n;
vector<C> one;
vector<vector<C>> two;
vector<vector<int>> adj;
C read(int n){
 C c;c.n=n;
 int m;cin>>m;
 for(int i=0,a,b;i<m;++i){cin>>a>>b;c.pairs.push_back({a,b});}
 for(int o=0;o<2;++o){
  int r;cin>>r;
  while(r--){int a,b;cin>>a>>b;T t{a,b,{}}; int sc=fact[n]/(fact[a]*fact[b]*fact[n-a-b]);
   for(int i=0,s;i<=m;++i){cin>>s;t.c.push_back(s*sc);}
   c.t[o].push_back(t);
  }
 }
 return c;
}
P mul(const P&p,const C&c){
 P q;q.n=p.n+c.n;
 for(int o=0;o<2;++o){
  Z buf[24][24]={};
  for(auto &x:p.t[o])for(auto &y:c.t[o])buf[x.a+y.a][x.b+y.b]+=x.c[0]*y.c[0];
  for(int i=0;i<=q.n;++i)for(int j=0;j<=q.n-i;++j)if(buf[i][j])q.t[o].push_back({i,j,{buf[i][j]}});
 }
 return q;
}
bool test(const P&p,const C&c){
 Z out[30]={};
 for(int o=0;o<2;++o)for(auto &x:p.t[o])for(auto &y:c.t[o]){
   int a=x.a+y.a,b=x.b+y.b;
   Z w=x.c[0]*fact[a]*fact[b]*fact[p.n+c.n-a-b];
   for(int i=0;i<(int)y.c.size();++i)out[i]+=w*y.c[i];
 }
 assert(out[0]);
 for(int i=1;i<=(int)c.pairs.size();++i)if(out[0]<=3*out[i]&&3*out[i]<=2*out[0])return true;
 return false;
}
long long checked=0,resolved=0;int maxk=0;
void verify(const vector<int>&v){
 ++checked;maxk=max(maxk,(int)v.size());
 if(v.empty()){++resolved;return;}
 for(int i=0;i<(int)v.size();++i){
  P p=zero;
  for(int k=0;k<(int)v.size();++k)if(k!=i)p=mul(p,one[v[k]]);
  if(test(p,one[v[i]])){++resolved;return;}
 }
 for(int i=0;i<(int)v.size();++i)for(int j=i+1;j<(int)v.size();++j){
   P p=zero;
   for(int k=0;k<(int)v.size();++k)if(k!=i&&k!=j)p=mul(p,one[v[k]]);
   if(test(p,two[v[i]][v[j]])){++resolved;return;}
 }
 // No pair in any local event means chain, other than when anchors are
 // incomparable but omitted because both local sets are empty (above).
 bool bad=false;
 for(int x:v)bad|=one[x].pairs.size()>0;
 for(int x:v)for(int y:v)if(x<y)bad|=two[x][y].pairs.size()>0;
 if(bad){cout<<"FAIL:";for(int x:v)cout<<" "<<x;cout<<endl;exit(1);}
 ++resolved;
}
void go(vector<int>&v,const vector<int>&X){
 verify(v);
 for(int i:X){
  vector<int>Y;set_intersection(X.begin(),X.end(),adj[i].begin(),adj[i].end(),back_inserter(Y));
  v.push_back(i);go(v,Y);v.pop_back();
 }
}
int main(){
 fact[0]=1;for(int i=1;i<32;++i)fact[i]=i*fact[i-1];
 for(int o=0;o<2;++o)zero.t[o].push_back({0,0,{1}});
 cin>>n;for(int i=0;i<n;++i){int k;cin>>k;one.push_back(read(k));}
 two.assign(n,vector<C>(n));adj.resize(n);
 int m;cin>>m;while(m--){int i,j;cin>>i>>j;two[i][j]=read(one[i].n+one[j].n);adj[i].push_back(j);}
 vector<int> v,X(n);iota(X.begin(),X.end(),0);go(v,X);
 cout<<checked<<" "<<resolved<<" max blocks "<<maxk<<endl;
}
