// Search affine group lifts after gauge, affine translation, and scaling.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Arc {int v,id,sign;};
struct Search {
  int n,p,omega,D,r=0;
  int powers[3],a[5]{},b[5]{},q=0;
  vector<Arc> g[8];
  vector<array<int,3>> lift;
  vector<uint64_t> seen;
  vector<vector<uint32_t>> endpoints;
  uint64_t stamp=0; int start=0;
  int path[17]{};
  uint64_t counts[5]{},weighted[5]{};
  Search(int n_,int p_):n(n_),p(p_),omega(2),D(3*p),lift(n*D),seen(n*D),endpoints(n*D) {
    while(omega<p && (omega*omega+omega+1)%p)++omega;
    assert(omega<p && p>=7);
    powers[0]=1;powers[1]=omega;powers[2]=omega*omega%p;
    int uf[8];iota(uf,uf+n,0);
    auto root=[&](int v){while(uf[v]!=v)v=uf[v];return v;};
    for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)
      if(n==6?u/3!=v/3:__builtin_popcount(u^v)==1) {
        int i=-1,x=root(u),y=root(v);
        if(x!=y) uf[x]=y; else i=r++;
        g[u].push_back({v,i,1});g[v].push_back({u,i,-1});
      }
  }
  void setGraph(){
    for(int u=0;u<n;++u)for(int j=0;j<3;++j){
      const auto e=g[u][j];int av=e.id<0?0:a[e.id],bv=e.id<0?0:b[e.id];
      if(e.sign==-1){bv=(3-bv)%3;av=(p-av*powers[bv]%p)%p;}
      for(int x=0;x<3;++x){
        const int d1=u*D+x*p, d2=e.v*D+((x+bv)%3)*p;
        const int shift=av*powers[x]%p;
        for(int y=0;y<p;++y)lift[d1+y][j]=d2+((y+shift)%p);
      }
    }
  }
  bool dfs(int x,int left) {
    if(left==1) return lift[x][0]==start||lift[x][1]==start||lift[x][2]==start;
    for(int y:lift[x])if(y>=start && seen[y]!=stamp) {
      seen[y]=stamp;
      if(dfs(y,left-1))return true;
      seen[y]=0;
    }
    return false;
  }
  bool shortcycle(int len) {
    for(start=0;start<n*D;start+=D) {
      seen[start]=++stamp;
      if(dfs(start,len))return true;
    }
    return false;
  }
  bool meet(int x,uint32_t code) {
    for(auto prev:endpoints[x]) {
      if((prev&3)==(code&3))continue;
      int y=start;
      bool bad=false;
      for(int j=1;j<16&&!bad;++j,prev>>=2) {
        y=lift[y][prev&3];
        bad=seen[y]==stamp;
      }
      if(!bad)return true;
    }
    endpoints[x].push_back(code);
    return false;
  }
  bool half(int i,uint32_t code) {
    auto x=path[i-1];
    for(unsigned j=0;j<3;++j){
      auto y=lift[x][j];
      if(y<start||seen[y]==stamp)continue;
      path[i]=y;seen[y]=stamp;
      uint32_t c=code|(j<<(2*(i-1)));
      if(i==16?meet(y,c):half(i+1,c))return true;
      seen[y]=0;
    }
    return false;
  }
  bool c32() {
    for(start=0;start<n*D;start+=D) {
      for(auto& v:endpoints)v.clear();
      seen[start]=++stamp;
      path[0]=start;
      if(half(1,0))return true;
    }
    return false;
  }
  void one(bool nonzero) {
    setGraph();
    int len=4,code=0;
    for(;len<=16 && !shortcycle(len);len*=2)++code;
    if(code==3 && !c32()) {
      ++code;cerr<<"no C4,C8,C16,C32: n="<<n<<" p="<<p<<" q="<<q<<" a=";
      for(int j=0;j<r;++j)cerr<<a[j]<<",";
      cerr<<'\n';
      if(getenv("STOP_FIRST"))exit(3);
    }
    ++counts[code];
    weighted[code]+=uint64_t(q==0?1:p)*(nonzero?p-1:1);
  }
  void enumerate(int i,int fixed,bool occupied) {
    if(i<0) abort();
    if(i>=r || i>=5){assert(i==r);one(occupied);return;}
    if(i==fixed) {a[i]=0;enumerate(i+1,fixed,occupied);return;}
    int limit=occupied?p:2;
    for(a[i]=0;a[i]<limit;++a[i])enumerate(i+1,fixed,occupied||a[i]!=0);
  }
  void run(int limit) {
    int Q=1;for(int i=0;i<r;++i)Q*=3;
    for(q=0;q<Q && (limit<0 || q<limit);++q) {
      int x=q,fixed=-1;
      for(int j=0;j<r;++j,x/=3){b[j]=x%3;if(fixed<0 && b[j])fixed=j;}
      enumerate(0,fixed,false);
      if(q%20==0) {cout<<"checkpoint "<<n<<' '<<p<<' '<<q;for(auto c:counts)cout<<' '<<c;cout<<endl;}
    }
    cout<<"summary "<<n<<' '<<p;for(auto c:counts)cout<<' '<<c;cout<<endl;
    cout<<"weighted "<<n<<' '<<p;for(auto c:weighted)cout<<' '<<c;cout<<endl;
    if(limit<0) {
      uint64_t whole=1;for(int j=0;j<r;++j)whole*=3*p;
      assert(accumulate(weighted,weighted+5,uint64_t(0))==whole);
    }
  }
};
int main(int argc,char**argv) {
  if(argc<3||argc>4)return 2;
  const int n=atoi(argv[1]),p=atoi(argv[2]);
  if((n!=6 && n!=8)||p<7||p>61)return 2;
  Search(n,p).run(argc==4?atoi(argv[3]):-1);
}
