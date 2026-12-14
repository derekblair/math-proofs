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
// Exact geometry in a chosen prime field. Prefix forms use free coordinates.
using I=int64_t;
constexpr int D=56;
using Form=array<I,D>;
using Row=array<I,D>;
using Rows=array<Row,D>;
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
  int slope=0, N=0, tor=0, twist=0, groupSize=0;
  int xval=0,yval=0;
  int mul[28][28]{},inv[28]{};
  int edgeRank=0;
  Rows active{};
  map<Rows,unsigned> seen;
  unsigned totalNodes=0;
  vector<unsigned> nodes;
  static I floor_div(I a,I b) {
    assert(b>0);
    I q=a/b;
    return (a%b<0)?q-1:q;
  }
  static void subtract(Row& a,const Row& b,I q) {
    for(int j=0;j<D;++j) {
      __int128 v=__int128(a[j])-__int128(q)*b[j];
      assert(v >= -(__int128(1)<<60) && v <= (__int128(1)<<60));
      a[j]=I(v);
    }
  }
  static Row reduce(const Rows& rows,Row x) {
    for(int i=0;i<D;++i)if(rows[i][i]){
      assert(rows[i][i]>0);
      if(x[i])subtract(x,rows[i],floor_div(x[i],rows[i][i]));
    }
    return x;
  }
  static Rows add(const Rows& rows,Row x) {
    x=reduce(rows,x);
    if(x==Row{})return rows;
    vector<Row> mat;
    for(auto r:rows)if(r!=Row{})mat.push_back(r);
    mat.push_back(x);
    Rows out{};
    int count=0;
    for(int k=0;k<D;++k) {
      int e=count;
      while(e<(int)mat.size() && !mat[e][k])++e;
      if(e==(int)mat.size())continue;
      swap(mat[count],mat[e]);
      for(int j=count+1;j<(int)mat.size();++j)while(mat[j][k]) {
        I q=mat[count][k]/mat[j][k];
        subtract(mat[count],mat[j],q);
        swap(mat[count],mat[j]);
      }
      if(mat[count][k]<0)for(auto& z:mat[count])z=-z;
      for(int j=0;j<count;++j)subtract(mat[j],mat[count],floor_div(mat[j][k],mat[count][k]));
      ++count;
    }
    for(int i=0;i<count;++i){
      int j=0;while(!mat[i][j])++j;
      out[j]=mat[i];
    }
    return out;
  }
  bool stratify(const Rows &rows,int depth) {
    auto [it,fresh]=seen.emplace(rows,totalNodes);
    if(!fresh)return true;
    const unsigned id=totalNodes++;
    if(nodes.size()<=unsigned(depth))nodes.resize(depth+1);
    ++nodes[depth];
    if(totalNodes>200000)exit(3);
    active=rows;
    // Formal parallel edges exclude all assignments in this row.
    for(int u=0;u<3;++u)for(int v=0;v<u;++v){
      State x{0,0,zero};
      if(next(x,adj[0][u])==next(x,adj[0][v])){
        cerr<<"parallel "<<id<<' '<<u<<' '<<v<<'\n';
        return true;
      }
    }
    bool found=cycle(4)||cycle(8)||cycle(16)||cycle32();
    if(!found){
      cerr<<"survivor "<<size<<' '<<slope<<" depth "<<depth<<" exponent";
      for(int i=0;i<edgeRank;++i)cerr<<' '<<qExp[i];
      cerr<<" rows";
      for(Row r:rows)for(I v:r)cerr<<' '<<v;
      cerr<<'\n';
      return false;
    }
    vector<State> st;
    State x{witness[0],0,zero}; st.push_back(x);
    for(unsigned i=1;i<witness.size();++i) {
      const auto &a=adj[x.vertex];
      if(i==1)assert(x.vertex==witness[0]);
      x=next(x,a[witness[i]]);
      if(i+1<witness.size())st.push_back(x);
    }
    assert(st[0]==x);
    vector<tuple<unsigned,unsigned,Rows>> children;
    vector<int> currentWitness=witness;
    for(unsigned i=0;i<st.size();++i)for(unsigned j=0;j<i;++j) {
      const State &x=st[i],&y=st[j];
      if(x.vertex!=y.vertex||x.exp!=y.exp)continue;
      Row h{};
      for(int k=0;k<D;++k) h[k]=x.form[k]-y.form[k];
      Rows rr=rows;
      for(int e=0;e<groupSize;++e) {
        Row hh{};
        for(int j=0;j<2;++j)for(int v=0;v<groupSize;++v)
          hh[j*groupSize+mul[v][e]]=h[j*groupSize+v];
        rr=add(rr,hh);
      }
      assert(rr!=rows);
      children.emplace_back(i,j,rr);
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
        witness.push_back(start);
        for(int j=1;j<=depth;++j) witness.push_back(used[j]);
        vector<int> reverse;
        x=path[0]; cd=l->second;
        for(int j=0;j<depth;++j,cd>>=2) {
          reverse.push_back(cd&3);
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
      used[i]=j;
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
  int qExp[5]{}, start=0, length=0, used[17]{};
  uint64_t all=1;
  explicit Runner(int n):size(n) {
    edgeRank=2;rank=6;all=9;
    for(int side=0;side<2;++side)
      for(int i=-1;i<2;++i)adj[side].push_back({1-side,i,side?-1:1});
  }
  int normalize(int x,int y)const {
    int q=(x>=0)?x/N:-((-x+N-1)/N);
    int r=x-q*N;
    int c=(y-q*twist)%tor;
    if(c<0)c+=tor;
    return tor*r+c;
  }
  State next(const State &s,Arc a) {
    State t=s;t.vertex=a.u;
    if(a.q<0)return t;
    int exp=a.q==0?xval:yval;
    t.exp=mul[s.exp][a.sign==1?exp:inv[exp]];
    int u=a.sign==1?s.exp:t.exp;
    t.form[a.q*groupSize+u]+=a.sign;
    t.form=reduce(active,t.form);
    return t;
  }
  bool dfs(int i) {
    const State& s=path[i-1];
    for(unsigned k=0;k<adj[s.vertex].size();++k) {
      Arc a=adj[s.vertex][k];
      if(a.u<start)continue;
      State t=next(s,a);
      if(i==length) {
        if(t.vertex==start && t.exp==0 && t.form==zero) {
          witness.clear();
          witness.push_back(start);
          for(int j=1;j<i;++j)witness.push_back(used[j]);
          witness.push_back(k);
          return true;
        }
        continue;
      }
      if(find(path,path+i,t)!=path+i)continue;
      path[i]=t;
      used[i]=k;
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
  int run(int d,int k,int n,int c) {
    N=n;tor=d;twist=c;slope=k;groupSize=n*d;
    assert(groupSize<=28);
    xval=normalize(1,0);yval=normalize(k,1);
    for(int a=0;a<groupSize;++a)for(int b=0;b<groupSize;++b){
      mul[a][b]=normalize(a/d+b/d,a%d+b%d);
      if(mul[a][b]==0)inv[a]=b;
    }
    for(int a=-4;a<=4;++a)for(int b=-4;b<=4;++b)
      if(abs(a)+abs(b)<=4&&gcd(a,b)==1&&normalize(a+k*b,b)==0){
        cout<<"primitive "<<d<<' '<<k<<' '<<n<<' '<<c<<endl;
        return 0;
      }
    bool proved=stratify(Rows{},0);
    if(!proved){cout<<"not covered "<<d<<' '<<k<<' '<<n<<' '<<c<<endl;return 3;}
    cerr<<"root "<<d<<' '<<k<<' '<<n<<' '<<c<<" 0"<<'\n';
    cout<<"covered "<<d<<' '<<k<<' '<<n<<' '<<c;
    for(auto q:nodes)cout<<' '<<q;
    cout<<endl;return 0;
  }
};
int main(int argc,char**argv){
  if(argc!=5)return 1;
  int d=atoi(argv[1]),k=atoi(argv[2]),n=atoi(argv[3]),c=atoi(argv[4]);
  if(d<2||d>4||(k!=0&&k!=-1)||n<1||n*d>28||c<0||c>=d)return 2;
  return Runner(2).run(d,k,n,c);
}
