#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
#include <unordered_map>
#include <set>
#include <map>
#include <tuple>
using namespace std;
// Exact geometry in F_p[z]/(z²+z+1) for p=2,5. Prefix forms use free coordinates.
using Form=array<int,5>;
using Rows=array<Form,5>;
const Form zero{};

struct Arc{int u, q, sign;};
struct State{int vertex, exp; Form form;};
bool operator==(State const& x,State const& y) {
  return x.vertex==y.vertex && x.exp==y.exp && x.form==y.form;
}
struct Hash {
  size_t operator()(const State& x)const{
    size_t h=uint64_t(x.vertex*3+x.exp);
    for(int a:x.form)h=(h^uint32_t(a))*1099511628211ULL;
    return h;
  }
};
struct Runner {
  unordered_multimap<State,uint32_t,Hash> keys;
  vector<int> witness;
  int p,pow3[3];
  int A[25][25]{}, S[25][25]{}, M[25][25]{}, I[25]{};
  Rows coeff{};
  map<Rows,unsigned> seen;
  unsigned totalNodes=0;
  array<unsigned,6> nodes{};
  int mod(int x) const { return ((x%p)+p)%p; }
  void setCoeffs(const Rows &rows) {
    coeff={};
    for(int i=0;i<rank;++i) {
      if(rows[i][i]) {
        for(int j=0;j<rank;++j) if(!rows[j][j]) coeff[i][j]=S[0][rows[i][j]];
      } else coeff[i][i]=1;
    }
  }
  Rows add(Rows rows,Form ax) {
    // ax already expressed solely on the free columns.
    int i=0;while(i<rank && !ax[i])++i;
    assert(i<rank && rows[i][i]==0);
    int v=I[ax[i]];
    for(int j=0;j<rank;++j) ax[j]=M[ax[j]][v];
    for(int k=0;k<rank;++k) if(rows[k][k]) {
      int m=rows[k][i];
      for(int j=0;j<rank;++j)rows[k][j]=S[rows[k][j]][M[m][ax[j]]];
    }
    rows[i]=ax;return rows;
  }
  bool stratify(const Rows &rows,int depth) {
    auto [it,fresh]=seen.emplace(rows,totalNodes);
    if(!fresh)return true;
    const unsigned id=totalNodes++;
    ++nodes[depth];
    setCoeffs(rows);
    bool found=cycle(4)||cycle(8)||cycle(16)||cycle32();
    if(!found){
      cerr<<"survivor "<<size<<' '<<p<<" depth "<<depth<<" exponent";
      for(int i=0;i<rank;++i)cerr<<' '<<qExp[i];
      cerr<<" rows";
      for(Form r:rows)for(int v:r)cerr<<' '<<v;
      cerr<<'\n';
      return false;
    }
    vector<State> st;
    State x{witness[0],0,zero}; st.push_back(x);
    for(unsigned i=1;i<witness.size();++i) {
      auto &a=adj[x.vertex];
      auto it=find_if(a.begin(),a.end(),[&](Arc z){return z.u==witness[i];});
      assert(it!=a.end());
      x=next(x,*it);
      if(i+1<witness.size())st.push_back(x);
    }
    assert(st[0]==x);
    vector<tuple<unsigned,unsigned,Rows>> children;
    vector<int> currentWitness=witness;
    for(unsigned i=0;i<st.size();++i)for(unsigned j=0;j<i;++j) {
      const State &x=st[i],&y=st[j];
      if(x.vertex!=y.vertex||x.exp!=y.exp)continue;
      Form h{};for(int k=0;k<rank;++k) h[k]=S[x.form[k]][y.form[k]];
      assert(h!=zero);
      children.emplace_back(i,j,add(rows,h));
    }
    vector<tuple<unsigned,unsigned,unsigned>> childIds;
    for(const auto& [i,j,child]:children){
      if(!stratify(child,depth+1))return false;
      childIds.emplace_back(i,j,seen.at(child));
    }
    cerr<<"node "<<id<<' '<<currentWitness.size();
    for(int v:currentWitness)cerr<<' '<<v;
    for(const auto& [i,j,c]:childIds)cerr<<' '<<i<<' '<<j<<' '<<c;
    cerr<<'\n';
    return true;
  }
  bool meet(const State& end,uint32_t code,int depth) {
    auto [l,r]=keys.equal_range(end);
    for(;l!=r;++l) {
      if((l->second&3)==(code&3))continue;
      State x=path[0];
      uint32_t cd=l->second;
      bool collide=false;
      for(int i=1;i<depth && !collide;++i,cd>>=2) {
        x=next(x,adj[x.vertex][cd&3]);
        for(int j=1;j<depth;++j)if(x==path[j]){collide=true;break;}
      }
      if(!collide) {
        witness.clear();
        for(int j=0;j<=depth;++j) witness.push_back(path[j].vertex);
        vector<int> reverse;
        x=path[0]; cd=l->second;
        for(int j=0;j<depth;++j,cd>>=2) {
          reverse.push_back(x.vertex);
          x=next(x,adj[x.vertex][cd&3]);
        }
        witness.insert(witness.end(),reverse.rbegin(),reverse.rend());
        return true;
      }
    }
    keys.emplace(end,code);
    return false;
  }
  bool visit(int i,uint32_t code) {
    auto& s=path[i-1];
    for(unsigned j=0;j<adj[s.vertex].size();++j) {
      Arc a=adj[s.vertex][j];
      if(a.u<start)continue;
      State t=next(s,a);
      if(find(path,path+i,t)!=path+i)continue;
      path[i]=t;
      uint32_t co=code|(j<<(2*(i-1)));
      if(i==16) {
        if(meet(t,co,i))return true;
      } else if(visit(i+1,co))return true;
    }
    return false;
  }
  bool cycle32() {
    for(start=0;start<size;++start) {
      keys.clear();
      path[0]={start,0,zero};
      if(visit(1,0))return true;
    }
    return false;
  }
  int size, rank=0;
  vector<Arc> adj[8];
  State path[17]{};
  int qExp[5]{}, start=0, length=0;
  uint64_t all=1;
  Runner(int n,int prime):p(prime),size(n) {
    pow3[0]=1;pow3[1]=p;pow3[2]=p*p-1;
    for(int x=0;x<p*p;++x) for(int y=0;y<p*p;++y){
      int a=x%p,b=x/p,c=y%p,d=y/p;
      A[x][y]=mod(a+c)+p*mod(b+d);
      S[x][y]=mod(a-c)+p*mod(b-d);
      M[x][y]=mod(a*c-b*d)+p*mod(a*d+b*c-b*d);
      if(M[x][y]==1)I[x]=y;
    }
    for(int x=1;x<p*p;++x)assert(I[x]);
    int uf[8]; iota(uf,uf+n,0);
    auto root=[&](int v){while(v!=uf[v])v=uf[v];return v;};
    for(int u=0;u<n;++u) for(int v=u+1;v<n;++v) {
      bool edge=n==6?u/3!=v/3:__builtin_popcount(u^v)==1;
      if(!edge)continue;
      int a=root(u),b=root(v),i=-1;
      if(a==b){i=rank++; all*=3;}else uf[a]=b;
      adj[u].push_back({v,i,1}); adj[v].push_back({u,i,-1});
    }
  }
  State next(const State &s,Arc a) {
    State t=s; t.vertex=a.u;
    if(a.q<0)return t;
    t.exp=(s.exp+a.sign*qExp[a.q]+3)%3;
    const int exponent=a.sign==1?s.exp:t.exp;
    for(int j=0;j<rank;++j) {
      int inc=M[pow3[exponent]][coeff[a.q][j]];
      t.form[j]=(a.sign==1?A:S)[t.form[j]][inc];
    }
    return t;
  }
  bool dfs(int i) {
    const State& s=path[i-1];
    for(auto a:adj[s.vertex]) {
      if(a.u<start)continue;
      State t=next(s,a);
      if(i==length) {
        if(t.vertex==start && t.exp==0 && t.form==zero) {
          witness.clear();
          for(int j=0;j<i;++j)witness.push_back(path[j].vertex);
          witness.push_back(start);
          return true;
        }
        continue;
      }
      bool repeats=false;
      for(int j=0;j<i;++j)
        if(t.vertex==path[j].vertex && t.exp==path[j].exp && t.form==path[j].form){repeats=true;break;}
      if(repeats)continue;
      path[i]=t;
      if(dfs(i+1))return true;
    }
    return false;
  }
  bool cycle(int len) {
    length=len;
    for(start=0;start<size;++start) {
      path[0]={start,0,zero};
      if(dfs(1))return true;
    }
    return false;
  }
  void run(int only) {
    for(unsigned i=0;i<all;++i) {
      if(only>=0 && int(i)!=only)continue;
      unsigned x=i;
      for(int j=0;j<rank;++j){qExp[j]=x%3;x/=3;}
      assert(!x);
      seen.clear();nodes={};
      Rows initial{};
      // By affine conjugation the first nontrivial quotient label has translation zero.
      for(int j=0;j<rank;++j)if(qExp[j]){initial[j][j]=1;break;}
      bool proved=stratify(initial,0);
      if(proved)cerr<<"root "<<size<<' '<<i<<' '<<seen.at(initial)<<'\n';
      cout<<size<<' '<<p<<' '<<i<<' '<<(proved?"covered":"not covered");
      for(auto c:nodes)cout<<' '<<c;
      cout<<endl;
    }
  }
};
int main(int c,char**v){
  if(c<3||c>4)return 1;
  int n=atoi(v[1]),p=atoi(v[2]);
  if((n!=6 && n!=8)||(p!=2 && p!=5))return 2;
  Runner(n,p).run(c==4?atoi(v[3]):-1);
}
