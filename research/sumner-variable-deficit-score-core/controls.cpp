#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using W=uint32_t;
using A=vector<W>;
int pop(W x){return __builtin_popcount(x);}
int first(W x){assert(x);return __builtin_ctz(x);}
W bit(int x){assert(0<=x&&x<32);return W(1)<<x;}
A tournament(int m,uint64_t x){
 A O(m);
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++,x>>=1)
   if(x&1)O[j]|=bit(i);else O[i]|=bit(j);
 return O;
}
A circle(int m){
 assert(m%2);A O(m);
 for(int i=0;i<m;i++)for(int j=1;j<=m/2;j++)O[i]|=bit((i+j)%m);
 return O;
}
struct Tree{A out,adj;};
Tree orient(int n,const vector<pair<int,int>>& E,int s){
 Tree T{A(n),A(n)};
 for(auto [u,v]:E){
  T.adj[u]|=bit(v);T.adj[v]|=bit(u);
  if(s&1)swap(u,v);
  T.out[u]|=bit(v);s>>=1;
 }
 return T;
}
string code(const Tree& T,int v,int p){
 vector<string> C;
 for(W W=T.adj[v];W;W&=W-1){
  int j=first(W);
  if(j!=p)C.push_back(string(T.out[v]&bit(j)?"+":"-")+code(T,j,v));
 }
 sort(C.begin(),C.end());string R="(";
 for(auto const& s:C)R+=s;
 return R+")";
}
int component(const Tree& T,int v,int p){
 int k=1;
 for(W W=T.adj[v]&~bit(p);W;W&=W-1)k+=component(T,first(W),v);
 return k;
}
struct Pattern{Tree T;int d,r,t,maxs;vector<int> Q, As, deltas;};
vector<Pattern> targets(int n){
 map<string,Pattern> records;
 int J=1;for(int i=0;i<n-2;i++)J*=n;
 for(int u=0;u<J;u++){
  vector<int> q(n-2),degree(n,1);
  int P=u;for(int& x:q){x=P%n;P/=n;degree[x]++;}
  vector<pair<int,int>> E;
  for(int x:q){
   int y=find(degree.begin(),degree.end(),1)-degree.begin();
   E.emplace_back(x,y);degree[x]--;degree[y]--;
  }
  int a=find(degree.begin(),degree.end(),1)-degree.begin(),b=find(degree.begin()+a+1,degree.end(),1)-degree.begin();E.emplace_back(a,b);
  for(int f=0;f<1<<(n-1);f++){
   Tree T=orient(n,E,f);int d=0,r=0,t=0,maxs=0;bool ok=true;vector<int> Q,As,ds;
   for(W W=T.adj[0];W;W&=W-1){
    int i=first(W);
    if(!(T.out[0]&bit(i))){d++;if(pop(T.adj[i])!=1)ok=false;continue;}
    if(T.out[i])ok=false;
    r++;Q.push_back(i);vector<pair<int,int>> P;
    for(auto X=T.adj[i]&~bit(0);X;X&=X-1){
     int b=component(T,first(X),i);P.emplace_back(max(0,b-2),b);
    }
    sort(P.rbegin(),P.rend());int tot=0,need=0;
    for(auto [s,b]:P){tot+=b;need=max(need,tot+s);}
    As.push_back(tot);ds.push_back(need-tot);t+=tot>0;maxs=max(maxs,need-tot);
   }
   if(!ok||!d||!r||(t&&d<(r+t)/2+maxs))continue;
   auto key=code(T,0,-1);
   records.try_emplace(key,Pattern{move(T),d,r,t,maxs,Q,As,ds});
  }
 }
 vector<Pattern> R;for(auto& [_,X]:records)R.push_back(move(X));return R;
}
bool any_embed(const Tree &T,const A&O,vector<int> I={}){
 int n=T.adj.size(),m=O.size();W full=bit(m)-1;
 if(I.empty())I.assign(n,-1);W used=0;
 for(int i=0;i<n;i++)if(I[i]>=0){
  if(used&bit(I[i]))return false;
  for(int j=0;j<i;j++)if(I[j]>=0&&(T.adj[i]&bit(j))&&bool(T.out[i]&bit(j))!=bool(O[I[i]]&bit(I[j])))return false;
  used|=bit(I[i]);
 }
 auto search=[&](auto&& self,W used)->bool{
  int choose=-1;W pool=full&~used;
  for(int i=0;i<n;i++)if(I[i]<0){
   W P=full&~used;
   for(W B=T.adj[i];B;B&=B-1){
    int j=first(B);if(I[j]<0)continue;
    P&=(T.out[i]&bit(j))?~O[I[j]]:O[I[j]];
   }
   if(!P)return false;
   if(choose<0||pop(P)<pop(pool)){pool=P;choose=i;}
  }
  if(choose<0)return true;
  for(W W=pool;W;W&=W-1){I[choose]=first(W);if(self(self,used|bit(I[choose])))return true;}
  I[choose]=-1;return false;
 };
 return search(search,used);
}
void run_sink(const Pattern& T,const A&O){
 int A0=accumulate(T.As.begin(),T.As.end(),0);
 int tau=T.d+A0,m=O.size();W L=0;
 for(int i=0;i<m;i++)if(m-1-pop(O[i])>=tau)L|=bit(i);
 assert(pop(L)>=2*T.r);
 int p=first(L);
 for(W K=L;K;K&=K-1)if(pop(O[first(K)]&L)>pop(O[p]&L))p=first(K);
 W B=0;
 for(W K=O[p]&L;K&&pop(B)<T.r;K&=K-1)B|=bit(first(K));
 assert(pop(B)==T.r);
 vector<pair<int,int>> V;
 for(W C=B;C;C&=C-1){int q=first(C);V.emplace_back(T.r-1-pop(O[q]&B),q);}
 sort(V.begin(),V.end());
 for(int j=0;j<T.r;j++)assert(V[j].first<=(T.r+j-1)/2);
 vector<int> as(T.r);iota(as.begin(),as.end(),0);
 stable_sort(as.begin(),as.end(),[&](int x,int y){return bool(T.As[x])>bool(T.As[y]);});
 vector<int> fixed(T.T.adj.size(),-1);fixed[0]=p;
 vector<pair<int,int>> W;
 for(int j=0;j<T.r;j++){
  int z=as[j];fixed[T.Q[z]]=V[j].second;
  if(T.As[z])W.emplace_back(1+V[j].first+T.deltas[z],T.As[z]);
 }
 sort(W.rbegin(),W.rend());
 int pref=0;for(auto [sl,mass]:W){pref+=mass;assert(pref+sl<=T.d+A0);}
 assert(any_embed(T.T,O,fixed));
}

int lambda(int r){
 int m=r;
 for(int a=0;a<r;a++){int y=2*(r+a);m=min(m,(2*a*a+r*(r-1)+y-1)/y);}
 return m;
}
Tree fan(int r,int t){
 vector<pair<int,int>> e;
 for(int i=1;i<=r;i++)e.emplace_back(0,i);
 for(int i=0;i<t;i++)e.emplace_back(1,r+1+i);
 return orient(r+t+1,e,0);
}
void run_fan(const A&O,int r){
 assert(O.size()==size_t(2*r));
 W full=bit(2*r)-1;
 int p=0;
 for(int v=1;v<2*r;v++)if(pop(O[v])>pop(O[p]))p=v;
 W B=O[p],A=full&~(B|bit(p));int D=pop(B),a=D-r,h=pop(A),count=0,gain=0;
 assert(a>=0&&a<r);
 int best=-1,sel=-1;
 for(W C=B;C;C&=C-1){
  int v=first(C),s=pop(O[v]&A),j=min(a,pop(O[v]&B));count+=s;gain+=j;
  if(s+j>best)best=s+j,sel=v;
 }
 assert(2*count>=h*(h+1)&&2*gain>=2*a*D-a*(a+1));
 int t=lambda(r);assert(best>=t);
 vector<int> F(r+t+1,-1);F[0]=p;F[1]=sel;
 W extra=0;
 for(W C=O[sel]&A;C&&pop(extra)<t;C&=C-1)extra|=bit(first(C));
 for(W C=O[sel]&B;C&&pop(extra)<t; C&=C-1)extra|=bit(first(C));
 assert(pop(extra)==t&&pop(extra&B)<=a);
 W q=B&~(extra|bit(sel));
 for(int i=2;i<=r;i++){F[i]=first(q);q&=q-1;}
 for(int i=0;i<t;i++){F[1+r+i]=first(extra);extra&=extra-1;}
 auto C=fan(r,t);
 assert(any_embed(C,O,F));
 if(r<=3)assert(any_embed(C,O));
}
int main(){
 for(int n=3;n<=5;n++){
  int m=2*n-3,k=m*(m-1)/2;auto P=targets(n);
  uint64_t amount=uint64_t(1)<<k;
  for(uint64_t s=0;s<amount;s++){
   auto O=tournament(m,s);
   for(auto& T:P)run_sink(T,O);
  }
  int active=0,extended=0;for(auto &T:P){active+=T.t>0;extended+=T.t&&T.d<T.r+T.maxs;}
  cout<<"order "<<n<<" hosts "<<amount<<" rooted targets "<<P.size()<<" active "<<active<<" improved-only "<<extended<<" exact target-host checks "<<amount*P.size()<<'\n';
 }
 for(int r=1;r<=3;r++){
  int m=2*r;uint64_t count=uint64_t(1)<<(m*(m-1)/2);
  for(uint64_t s=0;s<count;s++)run_fan(tournament(m,s),r);
  cout<<"fan r="<<r<<" added "<<lambda(r)<<" exhaustive hosts "<<count<<'\n';
 }
 mt19937_64 rng(912251);
 for(int r=4;r<=12;r++)for(int z=0;z<400;z++){
  int m=2*r; A O(m);
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)
   if(rng()&1)O[i]|=bit(j);else O[j]|=bit(i);
  run_fan(O,r);
 }
 for(int r=1;r<=128;r++)assert(lambda(r)>=4*r/9);
 for(int n=4;n<=15;n++){
  int m=2*n-4;auto O=circle(m-1);for(auto& l:O)l|=bit(m-1);O.push_back(0);
  bool hit=false;
  for(auto u:O)if(pop(u)>=1 && m-1-pop(u)>=n-2)hit=true;
  assert(!hit);
  auto R=circle(2*n-3);
  assert(all_of(R.begin(),R.end(),[&](W u){return pop(u)<n-1;}));
 }
 cout<<"3600 seeded larger fan constructions; exact score obstructions at orders 4–15 PASS"<<'\n';
}
