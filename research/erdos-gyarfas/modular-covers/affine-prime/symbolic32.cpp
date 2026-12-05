#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
#include <unordered_map>
using namespace std;
// Formal arithmetic with z^2+z+1=0. Prefix forms are pairs in Z[z]^5.
using Form=array<int,10>;
const Form zero{};
const int pw[3][2]={{1,0},{0,1},{-1,-1}};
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
  Runner(int n):size(n) {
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
    for(int j=0;j<2;++j)t.form[2*a.q+j]+=a.sign*pw[exponent][j];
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
  void run() {
    unsigned counts[5]{};
    vector<int> no;
    for(unsigned i=0;i<all;++i) {
      unsigned x=i;
      for(int j=0;j<rank;++j) {qExp[j]=x%3;x/=3;}
      assert(!x);
      int slot=0;
      for(;slot<3&&!cycle(4<<slot);++slot){}
      if(slot==3 && !cycle32()) {no.push_back(i); ++slot;}
      ++counts[slot];
      if(slot<4) {
        assert(witness.size()==unsigned(1+(4<<slot)));
        cerr << size << ' ' << i;
        for(int v:witness)cerr << ' ' << v;
        cerr << '\n';
      }
    }
    cout<<size<<" counts:";
    for(auto c:counts)cout<<" "<<c;
    cout<<"\nNo universally closing symbolically simple walk:";
    for(auto c:no)cout<<" "<<c;
    cout<<'\n';
  }
};
int main(){ Runner(6).run();Runner(8).run(); }
