#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using A=array<U,3>;
const U mask=0x7fffffffU;const int T[]={4,8,16,32};
U plusset(U a,U b){
 U out=0;
 // shifts are unsigned; keep lengths 0,...,30
 while(a){int i=__builtin_ctz(a);a&=a-1;out|=b<<i;}
 return out&mask;
}
struct Expr{int edges;vector<pair<int,int>> factors;};
vector<vector<Expr>> expressions(const vector<vector<int>>&g,int root){
 int n=g.size();
 vector<vector<Expr>> out(4);
 auto val=[&](int i,int a,int b){
  int o=-1;for(int k=0;k<3;k++)if(g[i][k]!=a&&g[i][k]!=b)o=k;
  assert(o>=0);return o; // index of omitted port
 };
 for(int u=0;u<n;u++)if(u!=root){
  vector<int> P={u};
  auto d=[&](auto&&self,int a,int seen)->void{
   if(P.size()>=3&&find(g[a].begin(),g[a].end(),u)!=g[a].end()){
    Expr e{int(P.size()),{}};
    for(int i=0;i<int(P.size());i++)e.factors.emplace_back(P[i],val(P[i],P[(i+P.size()-1)%P.size()],P[(i+1)%P.size()]));
    out[3].push_back(e);
   }
   for(int b:g[a])if(b!=root&&b>u&&!(seen>>b&1)){P.push_back(b);self(self,b,seen|1<<b);P.pop_back();}
  };
  d(d,u,1<<u);
 }
 for(int j=0;j<3;j++){
  int u=g[root][j],w=g[root][(j+1)%3];
  vector<int> P={u};
  auto d=[&](auto&&self,int a,int seen)->void{
   if(a==w){Expr e{int(P.size())-1,{}};
    for(int i=0;i<int(P.size());i++)e.factors.emplace_back(P[i],val(P[i],i?P[i-1]:root,i+1<int(P.size())?P[i+1]:root));
    out[j].push_back(e);return;
   }
   for(int b:g[a])if(b!=root&&!(seen>>b&1)){P.push_back(b);self(self,b,seen|1<<b);P.pop_back();}
  };
  d(d,u,1<<u);
 }
 return out;
}
set<A> run(const vector<vector<int>>&g,int root, const set<A>&states){
 vector<A> q;
 for(auto w:states)do{q.push_back(w);}while(next_permutation(w.begin(),w.end()));
 auto out=expressions(g,root);int n=g.size();
 auto eval=[&](const Expr&e,const vector<A>&X){
  if(e.edges>30)return U(0);
  U o=1u<<e.edges;
  for(auto [x,k]:e.factors)o=plusset(o,X[x][k]);
  return o;
 };
 // A current bitset supports positions up to 30, but an internal 32-cycle
 // can be tested by removing cycle edges as an offset before convolution.
 auto bad=[&](const Expr&e,const vector<A>&X){
  U o=1;for(auto[x,k]:e.factors)o=plusset(o,X[x][k]);
  for(int t:T)if(t>=e.edges&&t-e.edges<=30&&(o>>(t-e.edges)&1))return true;
  return false;
 };
 vector<A> X(n);set<A> Y;long long nodes=0,leaf=0,prune=0;
 vector<vector<Expr>> cy(n);
 for(auto &e:out[3]){int k=0;for(auto[x,i]:e.factors)k=max(k,x);cy[k].push_back(move(e));}
 auto search=[&](auto&& self,int i)->void{
  nodes++;
  if(i==n){
   leaf++;A R{};
   for(int j=0;j<3;j++)for(auto &e:out[j])R[j]|=eval(e,X);
   sort(R.begin(),R.end());Y.insert(R);return;
  }
  if(i==root){self(self,i+1);return;}
  for(auto w:q){
   X[i]=w;bool stop=false;
   for(const auto &e:cy[i])if(bad(e,X)){stop=true;break;}
   if(stop){prune++;continue;}
   self(self,i+1);
  }
 };
 search(search,0);
 cout<<"atom "<<n<<" variants "<<q.size()<<" nodes "<<nodes<<" prune "<<prune<<" accepted "<<leaf<<" states "<<Y.size()<<"\n";
 return Y;
}
vector<vector<int>> cube(){
 vector<vector<int>>g(8);for(int i=0;i<8;i++)for(int d:{1,2,4})g[i].push_back(i^d);
 return g;
}
int main(){
 set<A>S={{1,1,1},{6,6,6},{120,124,124},{32736,32760,32760}};
 for(A a:run(cube(),0,S))cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
}
