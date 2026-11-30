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
int main(int argc,char**argv){
  ofstream residual(argc>=2?argv[1]:"RESIDUE.ndjson");
  int goal=argc>=3?stoi(argv[2]):12;
  assert(goal>=10&&goal<=12);
  int start=goal==12?5:6,end=goal==12?10:goal-3;
  int threshold=goal+11;
  const long long expected[3]={42872,348459,4158044};
  vector<vector<int>> children(1);
  vector<int> size(1,1);
  for(int n=2;n<=goal;n++){
    int stop=children.size();vector<int> P;
    auto gen=[&](auto&& self,int left,int lo)->void{
      if(!left){children.push_back(P);size.push_back(n);return;}
      for(int i=lo;i<stop&&size[i]<=left;i++){
        P.push_back(i);self(self,left-size[i],i);P.pop_back();
      }
    };
    gen(gen,n-1,0);
  }
  map<U,Tree> skeletons;
  for(int id=0;id<(int)children.size();id++)if(size[id]==goal){
    Tree T;int k=0;
    auto scan=[&](auto&& self,int j)->int{
      int v=k++;
      for(int a: children[j]){
        int w=self(self,a);
        T.adj[v]|=1<<w; T.adj[w]|=1<<v;
      }
      return v;
    };
    scan(scan,id);assert(k==goal);
    auto key=rootedCodes(T,(1<<goal)-1).first;
    skeletons.try_emplace(key,T);
  }
  assert(skeletons.size()==(goal==12?551:goal==11?235:106));
  long long Usolved=0,Rsolved=0,Utotal=0,Rtotal=0;
  vector<array<long long,4>> byL(12);
  map<int,long long> misses;
  int step=0;
  vector<tuple<int,long long,int,U,int>> hardest;
  for(auto const &[ukey,root]:skeletons){
    int ell=0,W=(1<<goal)-1;
    vector<pair<int,int>> edges;
    for(int i=0;i<goal;i++){
      ell+=cnt(root.adj[i])==1;
      for(int S=root.adj[i];S;S&=S-1)if(fst(S)>i)edges.emplace_back(i,fst(S));
    }
    if(ell<start||ell>end)continue;
    assert(edges.size()==unsigned(goal-1));
    unordered_set<U> seen;
    for(int pattern=0;pattern<(1<<(goal-1));pattern++){
      Tree T=root;
      for(int k=0;k<goal-1;k++){
        auto [u,v]=edges[k];if(pattern&(1<<k))swap(u,v);
        T.out[u]|=1<<v;
      }
      auto [key,roots]=rootedCodes(T,W);
      if(!seen.insert(key).second)continue;
      Utotal++;Rtotal+=roots;
      int b=solve(T,W);
      auto&X=byL[ell];
      X[0]++;X[1]+=roots;
      if(b<=threshold){Usolved++;Rsolved+=roots;X[2]++;X[3]+=roots;}
      else{
        misses[b]+=roots; if(hardest.size()<24)hardest.emplace_back(b,roots,ell,ukey,pattern);
        residual<<"{\"key\":\""<<key<<"\",\"weight\":"<<roots<<",\"leaves\":"<<ell<<",\"bound\":"<<b<<",\"adj\":[";
        for(int i=0;i<goal;i++){if(i)residual<<',';residual<<T.adj[i];}
        residual<<"],\"out\":[";
        for(int i=0;i<goal;i++){if(i)residual<<',';residual<<T.out[i];}
        residual<<"]}\n";
      }
    }
    if(++step%50==0)cerr<<step<<" skeletons, roots "<<Rtotal<<" with "<<Rsolved<<" pass; memo "<<memo.size()<<'\n';
  }
  assert(Rtotal==expected[goal-10]);
  cout<<"skeletons "<<skeletons.size()<<" studied "<<step<<'\n';
  cout<<"leaf unrooted-total rooted-total unrooted-certified rooted-certified\n";
  for(int ell=start;ell<=end;ell++){cout<<ell;for(auto x:byL[ell])cout<<' '<<x;cout<<'\n';}
  cout<<"TOTAL "<<Utotal<<' '<<Rtotal<<' '<<Usolved<<' '<<Rsolved<<'\n';
  for(auto const &[u,k]:misses)cout<<"unresolved upper "<<u<<" weighted "<<k<<'\n';
  for(auto [u,r,l,k,p]:hardest)cout<<"sample "<<u<<' '<<r<<' '<<l<<' '<<k<<' '<<p<<'\n';
}
