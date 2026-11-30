#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <fstream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,12>;
int cnt(int s){return popcount(unsigned(s));}
int fst(int s){return countr_zero(unsigned(s));}
struct Tree {
  A adj{}, out{};
};
struct Code{U bits; int len;};
Code encode(const Tree& T,int W,int v,int p=-1){
  array<pair<int,U>,12> P{};
  int k=0;
  for(int V=T.adj[v]&W;V;V&=V-1){
    int w=fst(V); if(w==p)continue;
    auto [b,l]=encode(T,W,w,v);
    // Prefix-free data: 1 child marker, one sign bit, then child's data
    // without the sentinel; 0 terminates a node. Sentinel distinguishes codes.
    b=(U(1)<<l)|(U((T.out[v]>>w)&1)<<(l-1))|(b&((U(1)<<(l-1))-1));
    P[k++]={l+1,b};
  }
  sort(P.begin(),P.begin()+k);
  U bits=1;int len=1;
  for(int i=0;i<k;i++){auto [m,b]=P[i];bits=(bits<<m)|b;len+=m;}
  return {bits<<1,len+1};
}
pair<U,int> rootedCodes(const Tree& T,int W){
  array<U,12> V{};int k=0;
  for(int S=W;S;S&=S-1)V[k++]=encode(T,W,fst(S)).bits;
  sort(V.begin(),V.begin()+k);
  return {V[0],int(unique(V.begin(),V.begin()+k)-V.begin())};
}
int collect(const Tree& T,int W,int v,int p){
  int ans=1<<v;
  for(int S=T.adj[v]&W;S;S&=S-1)if(fst(S)!=p)ans|=collect(T,W,fst(S),v);
  return ans;
}
int raw(const Tree&T,int W){
  int n=cnt(W),L=0; if(n<=2)return n;
  bool anti=true;
  for(int S=W;S;S&=S-1){
    int v=fst(S),deg=cnt(T.adj[v]&W),out=cnt(T.out[v]&W);
    L+=deg==1;if(deg==2&&out==1)anti=false;
  }
  if(L==2)return n+(anti&&(n==3||n==5||n==7));
  int u=min({(18*n-23+6)/7,(3*(n+L)+1)/2-2,4*n-2*L-4});
  if(L==3&&n>=5)u=min(u,n+1);
  if(L==n-2)u=min(u,2*n-2);
  if(L==n-1){
    for(int S=W;S;S&=S-1){
      int v=fst(S);if(cnt(T.adj[v]&W)!=n-1)continue;
      int D=cnt(T.out[v]&W);
      u=min(u,2*n-2-(D>0&&D<n-1));
    }
  }
  auto monotone=[&](auto&& self,int v,int p,bool out)->bool{
    for(int S=T.adj[v]&W;S;S&=S-1){
      int w=fst(S);if(w==p)continue;
      if(bool(T.out[v]&(1<<w))!=out||!self(self,w,v,out))return false;
    }
    return true;
  };
  for(int S=W;S;S&=S-1){
    int v=fst(S),d=cnt(T.adj[v]&W),o=cnt(T.out[v]&W);
    bool ok=true;
    for(int Q=T.adj[v]&W;Q;Q&=Q-1){
      int w=fst(Q);
      if(!monotone(monotone,w,v,bool(T.out[v]&(1<<w)))){ok=false;break;}
    }
    if(ok)u=min(u,n+L-1-(o>0&&o<d));
  }
  return u;
}
unordered_map<U,uint8_t> memo;
struct Job{int p,n,u,distance,offset,attach,start,mask;};
struct Stage{array<Job,12> j{}; int k=0,W=0;};
int solve(const Tree&T,int W);
pair<Stage,Stage> lanes(const Tree&T,int W,const vector<int>& P,const array<array<int,12>,12>& branch,const array<array<int,12>,12>& seat){
  Stage L,R;int pathMask=0;
  for(int v:P)pathMask|=1<<v;
  for(int i=0;i<(int)P.size();i++){
    int v=P[i];
    for(int S=T.adj[v]&W&~pathMask;S;S&=S-1){
      int w=fst(S), M=branch[v][w], n=cnt(M),u=seat[v][w];
      bool outward=T.out[v]&(1<<w);
      auto& J=outward?R:L;
      int d=outward?int(P.size())-1-i:i;
      J.j[J.k++]={i,n,u,d,2*(u-n)+d,v,w,M};
    }
  }
  for(auto X:{&L,&R}){
    sort(X->j.begin(),X->j.begin()+X->k,[](auto a,auto b){return a.offset>b.offset;});
    int used=0;
    for(int k=0;k<X->k;k++){const auto& J=X->j[k];used+=J.n;X->W=max(X->W,2*used+J.offset-1);}
  }
  return {L,R};
}
void verify(const Tree&T,int W,const vector<int>& P,const Stage& L,const Stage& R){
  int usedAll=0,path=0;
  for(int i=0;i<(int)P.size();i++){
    int v=P[i];assert(W&(1<<v));assert(!(path&(1<<v)));path|=1<<v;
    if(i)assert(T.out[P[i-1]]&(1<<v));
  }
  usedAll=path;
  for(bool side:{false,true}){
    auto X=side?R:L;int used=0;
    for(int i=0;i<X.k;i++){
      const auto &j=X.j[i];int v=j.attach,w=j.start;
      assert(P[j.p]==v&&!(path&(1<<w))&&(T.adj[v]&(1<<w)));
      assert(bool(T.out[v]&(1<<w))==side);
      int d=side?int(P.size())-1-j.p:j.p;
      int C=collect(T,W,w,v);
      assert(C==j.mask&&cnt(C)==j.n&&j.u==solve(T,C)&&!(usedAll&C));
      // Median order from endpoint v into the actual preceding/following interval.
      assert((X.W+d+1)/2-d-used>=j.u);
      used+=cnt(C);usedAll|=C;
    }
  }
  assert(usedAll==W);
}
int solve(const Tree&T,int W){
  int n=cnt(W);
  if(n<=2)return n;
  U key=rootedCodes(T,W).first;
  if(auto v=memo.find(key);v!=memo.end())return v->second;
  int best=raw(T,W);
  if(best<=n)return memo[key]=best;
  array<array<int,12>,12> branch{},seat{};
  for(int S=W;S;S&=S-1){
    int v=fst(S);
    for(int A=T.adj[v]&W;A;A&=A-1){
      int w=fst(A);
      branch[v][w]=collect(T,W,w,v);
      seat[v][w]=solve(T,branch[v][w]);
    }
  }
  vector<int>P,Q;Stage BL,BR;
  auto dfs=[&](auto&& self,int v,int mask)->void{
    P.push_back(v);mask|=1<<v;
    auto [L,R]=lanes(T,W,P,branch,seat);
    if(int cand=P.size()+L.W+R.W;cand<best){best=cand;Q=P;BL=L;BR=R;}
    if(best>n)for(int S=T.out[v]&W&~mask;S;S&=S-1)self(self,fst(S),mask);
    P.pop_back();
  };
  for(int S=W;S&&best>n;S&=S-1)dfs(dfs,fst(S),0);
  if(!Q.empty())verify(T,W,Q,BL,BR);
  return memo[key]=best;
}
struct Profile{
 int n,delta,seat;
 vector<pair<int,int>> L,R;
 bool operator<(const Profile&r) const{
  auto K=[](const Profile&x){return tie(x.n,x.delta,x.seat,x.L,x.R);};
  return K(*this)<K(r);
 }
};
int oldSeat(const Tree&T,int W){
 int b=cnt(W),L=0;
 if(b<=2)return b;
 bool anti=true;
 for(int S=W;S;S&=S-1){int v=fst(S),d=cnt(T.adj[v]&W),o=cnt(T.out[v]&W);L+=d==1;if(d==2&&o==1)anti=false;}
 if(L==2)return b+(anti&&(b==3||b==5||b==7));
 int u=min({(18*b-23+6)/7,(3*(b+L)+1)/2-2,4*b-2*L-4});
 if(L==3&&b>=5)u=min(u,b+1);
 if(L==b-1)for(int S=W;S;S&=S-1){
   int v=fst(S);if(cnt(T.adj[v]&W)!=b-1)continue;
   int o=cnt(T.out[v]&W);
   u=min(u,2*b-2-(o>0&&o<b-1));
 }
 return u;
}
int width(vector<pair<int,int>> J){
 sort(J.begin(),J.end(),[](auto a,auto b){return a.first>b.first;});
 int done=0,W=0;
 for(auto [d,n]:J){done+=n;W=max(W,2*done+d-1);}
 // Verify original feedback conditions independently from the width expression.
 done=0;
 for(auto [d,n]:J){
  int distance=d&1,u=n+(d-distance)/2;
  assert((W+distance+1)/2-distance-done>=u);done+=n;
 }
 return W;
}
int main(){
 vector<vector<int>> children(1);
 vector<int> sizes(1,1);
 for(int n=2;n<=11;n++){
  int stop=children.size();vector<int>P;
  auto gen=[&](auto&& self,int left,int lo)->void{
   if(!left){children.push_back(P);sizes.push_back(n);return;}
   for(int i=lo;i<stop&&sizes[i]<=left;i++){
    P.push_back(i);self(self,left-sizes[i],i);P.pop_back();
   }
  };
  gen(gen,n-1,0);
 }
 vector<map<U,Tree>> shapes(12);
 for(int i=0;i<(int)children.size();i++){
  Tree T;int next=0,n=sizes[i],W=(1<<n)-1;
  auto build=[&](auto&& self,int i)->int{
   int v=next++;
   for(int j:children[i]){int w=self(self,j);T.adj[v]|=1<<w;T.adj[w]|=1<<v;}
   return v;
  };
  build(build,i);
  shapes[n].try_emplace(rootedCodes(T,W).first,T);
 }
 map<Profile,long long> G;
 const int rooted[12]={0,1,2,7,26,107,458,2058,9498,44947,216598,1059952};
 for(int n=1;n<=11;n++){
  int W=(1<<n)-1;long long count=0;
  for(auto const &[k,root]:shapes[n]){
   vector<pair<int,int>> edges;
   for(int v=0;v<n;v++)for(int S=root.adj[v];S;S&=S-1)if(fst(S)>v)edges.emplace_back(v,fst(S));
   unordered_set<U> seen;
   for(int w=0;w<(1<<(n-1));w++){
    Tree T=root;
    for(int i=0;i<(int)edges.size();i++){
     auto [a,b]=edges[i];if(w&(1<<i))swap(a,b);T.out[a]|=1<<b;
    }
    int d=oldSeat(T,W)-n, m=-1;
    vector<pair<int,Profile>> todo;
    for(int p=0;p<n;p++){
     U kf=encode(T,W,p).bits;
     if(!seen.insert(kf).second)continue;
     count++;if(m<0)m=solve(T,W);
     Profile P{n,d,m,{},{}};
     for(int S=T.adj[p];S;S&=S-1){
      int q=fst(S),C=collect(T,W,q,p),b=cnt(C),u=solve(T,C);
      ((T.out[p]&(1<<q))?P.R:P.L).push_back({b,u});
     }
     sort(P.L.begin(),P.L.end());sort(P.R.begin(),P.R.end());
     G[P]++;
    }
   }
  }
  assert(count==rooted[n]);
  cerr<<"order "<<n<<", rooted "<<count<<", cumulative groups "<<G.size()<<'\n';
 }
 vector<pair<Profile,long long>> F(G.begin(),G.end());
 assert(F[0].first.n==1&&F[0].second==1);
 vector<int> forest{0}; // reserve one outgoing singleton.
 long long total=0,old=0,newly=0,rootgroups=0,failedGroups=0;
 array<long long,13> raw{},passed{},tail{};
 auto test=[&](long long wt){
  total+=wt;rootgroups++;int largest=F[forest.back()].first.n;raw[largest]+=wt;
  vector<pair<int,int>> C;
  for(int a:forest){const auto g=F[a].first;C.push_back({2*g.delta,g.n});}
  if(width(C)<=23){old+=wt;return;}
  for(int i=0;i<(int)forest.size();i++){
   if(i&&forest[i]==forest[i-1])continue;
   const auto& x=F[forest[i]].first;
   vector<pair<int,int>> L(12,{0,1}),R;
   for(auto [n,u]:x.L)L.push_back({2*(u-n)+1,n});
   for(auto [n,u]:x.R)R.push_back({2*(u-n),n});
   for(int j=0;j<(int)forest.size();j++)if(i!=j){
    const auto &y=F[forest[j]].first;
    R.push_back({2*(y.seat-y.n)+1,y.n});
   }
   if(width(L)+width(R)<=45){newly+=wt;passed[largest]+=wt;return;}
  }
  tail[largest]+=wt;failedGroups++;
 };
 auto gen=[&](auto&& self,int lo,int rem,long long wt)->void{
  if(!rem){test(wt);return;}
  for(int i=lo;i<(int)F.size()&&F[i].first.n<=rem;i++){
   const auto &[p,w]=F[i];long long ways=1;
   int n=p.n;
   for(int k=1;k*n<=rem;k++){
    ways=ways*(w+k-1)/k;forest.push_back(i);
    self(self,i+1,rem-k*n,wt*ways);
   }
   for(int k=rem/n;k>0;k--)forest.pop_back();
  }
 };
 gen(gen,0,11,1);
 cout<<"groups "<<rootgroups<<" failed "<<failedGroups<<" total "<<total<<" old "<<old<<" new "<<newly<<" undecided "<<total-old-newly<<'\n';
 for(int n=1;n<=11;n++)cout<<n<<' '<<raw[n]<<' '<<passed[n]<<' '<<tail[n]<<'\n';
 assert(total==1686486&&old==308890);
}
