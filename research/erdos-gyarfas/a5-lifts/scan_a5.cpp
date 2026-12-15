#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using Bits=uint64_t;
constexpr unsigned N=60;
constexpr Bits full=(Bits{1}<<N)-1;
struct A5 {
  int mul[N][N]{}, inv[N]{}, conjugate[N][N]{};
  vector<array<int,5>> perm;
  A5() {
    array<int,5> a={0,1,2,3,4};
    do {int pairs=0;
      for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)pairs+=(a[i]>a[j]);
      if(!(pairs%2))perm.push_back(a);
    } while(next_permutation(a.begin(),a.end()));
    assert(perm.size()==N);
    for(unsigned i=0;i<N;++i)for(unsigned j=0;j<N;++j){
      array<int,5> c;
      for(int k=0;k<5;++k)c[k]=perm[i][perm[j][k]];
      auto it=lower_bound(perm.begin(),perm.end(),c);
      assert(it!=perm.end() && *it==c);
      mul[i][j]=it-perm.begin();
      if(mul[i][j]==0)inv[i]=j;
    }
    for(unsigned g=0;g<N;++g)for(unsigned x=0;x<N;++x)
      conjugate[g][x]=mul[mul[g][x]][inv[g]];
  }
} A;
struct Arc {int to,ch,sign;};
struct Scan {
  int n,rank=0,labels[5]{}, volt[8][3], start, path[17];
  vector<Arc> nb[8];
  vector<uint64_t> visited;
  vector<int> witness;
  vector<vector<uint32_t>> end;
  uint64_t tag=0, raw[5]{}, reps[5]{};
  explicit Scan(int n):n(n),visited(n*N),end(n*N) {
    int uf[8];iota(uf,uf+n,0);
    auto root=[&](int i){while(uf[i]!=i)i=uf[i];return i;};
    for(int u=0;u<n;++u) for(int v=u+1;v<n;++v) {
      if(!(n==6?u/3!=v/3:__builtin_popcount(u^v)==1))continue;
      int i=-1,x=root(u),y=root(v);
      if(x==y)i=rank++;else uf[x]=y;
      nb[u].push_back({v,i,1});nb[v].push_back({u,i,-1});
    }
    assert(rank==(n==6?4:5));
  }
  void build() {
    for(int u=0;u<n;++u)for(int j=0;j<3;++j){
      Arc e=nb[u][j]; int a=e.ch<0?0:labels[e.ch];
      volt[u][j]=e.sign>0?a:A.inv[a];
    }
  }
  int step(int w,int j)const{
    int u=w/N,h=w%N;
    return nb[u][j].to*N+A.mul[h][volt[u][j]];
  }
  bool dfs(int w,int left) {
    if(left==1)return step(w,0)==start||step(w,1)==start||step(w,2)==start;
    for(int j=0;j<3;++j) {
      int z=step(w,j);
      if(z<start||visited[z]==tag)continue;
      visited[z]=tag;
      if(dfs(z,left-1))return true;
      visited[z]=0;
    }
    return false;
  }
  bool cycle(int L) {
    for(start=0;start<int(n*N);start+=N){
      visited[start]=++tag;
      if(dfs(start,L))return true;
    }
    return false;
  }
  bool merge(int w,uint32_t code) {
    for(auto old:end[w]) {
      auto orig=old;
      if((old&3)==(code&3))continue;
      int x=start;bool collision=false;
      for(int k=1;k<16 && !collision;++k,old>>=2) {
        x=step(x,old&3);
        collision=visited[x]==tag;
      }
      if(!collision) {
        witness.assign(path,path+17);
        vector<int> back;
        x=start;
        for(int k=0;k<16;++k,orig>>=2){back.push_back(x);x=step(x,orig&3);}
        witness.insert(witness.end(),back.rbegin(),back.rend());
        return true;
      }
    }
    end[w].push_back(code);
    return false;
  }
  bool meet(int i,uint32_t code) {
    for(unsigned j=0;j<3;++j) {
      int s=step(path[i-1],j);
      if(s<start||visited[s]==tag)continue;
      path[i]=s;
      visited[s]=tag;
      uint32_t c=code|(j<<(2*(i-1)));
      if(i==16?merge(s,c):meet(i+1,c))return true;
      visited[s]=0;
    }
    return false;
  }
  bool c32() {
    for(start=0;start<int(n*N);start+=N){
      for(auto& l:end)l.clear();
      visited[start]=++tag;
      path[0]=start;
      if(meet(1,0))return true;
    }
    return false;
  }
  void evaluate(uint64_t weight) {
    build();
    int slot=0;while(slot<3 && !cycle(4<<slot))++slot;
    if(slot==3&&!c32()){
      ++slot;
      cerr<<"candidate "<<n<<" weight "<<weight<<" labels";
      for(int j=0;j<rank;++j)cerr<<' '<<labels[j];
      cerr<<'\n';
      if(getenv("STOP_FIRST"))exit(3);
    }
    if(slot==3){
      cerr<<"witness "<<n<<' '<<weight;
      for(int j=0;j<rank;++j)cerr<<' '<<labels[j];
      for(int w:witness)cerr<<' '<<w/N;
      cerr<<'\n';
    }
    ++reps[slot];raw[slot]+=weight;
  }
  void scan(int r, Bits stab,uint64_t weight) {
    if(r>=rank || r>=5){assert(r==rank); evaluate(weight);return;}
    Bits unseen=full;
    while(unseen){
      int x=__builtin_ctzll(unseen);
      Bits orbit=0,fix=0;
      for(Bits g=stab;g;g&=g-1){
        int h=__builtin_ctzll(g),y=A.conjugate[h][x];
        if(y==x)fix|=Bits{1}<<h;
        orbit|=Bits{1}<<y;
      }
      unseen&=~orbit;
      labels[r]=x;
      scan(r+1,fix,weight*__builtin_popcountll(orbit));
    }
  }
  void run() {
    scan(0,full,1);
    cout<<n<<" reps";for(auto c:reps)cout<<' '<<c;
    cout<<"\n"<<n<<" raw";for(auto c:raw)cout<<' '<<c;
    cout<<'\n';
    uint64_t want=1;for(int i=0;i<rank;++i)want*=N;
    assert(accumulate(raw,raw+5,uint64_t{0})==want);
  }
};
int main(int c,char**v){
  if(c!=2)return 2;
  int n=atoi(v[1]);
  if(n!=6&&n!=8)return 2;
  Scan(n).run();
}
