#include <cstdint>
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
int pop(U& b){int x=__builtin_ctzll(b);b&=b-1;return x;}
struct G { vector<U> a; vector<int> c; vector<U> out; int n()const{return a.size();} };
void req(bool h){if(!h)throw runtime_error("graph capacity or audit invariant");}
using Partition=vector<vector<int>>;
Partition refine(const G& g,Partition p){
  for(;;){
    vector<U> bits;
    for(auto& cl:p){U b=0;for(auto v:cl)b|=1ull<<v;bits.push_back(b);}
    Partition q;
    for(auto& cl:p){
      map<vector<int>,vector<int>> d;
      for(int v:cl){
        vector<int> row;for(auto b:bits){row.push_back(__builtin_popcountll(g.out[v]&b));row.push_back(__builtin_popcountll((g.a[v]^g.out[v])&b));}
        d[row].push_back(v);
      }
      for(auto& [sig,vs]:d)q.push_back(move(vs));
    }
    if(q.size()==p.size())return q;
    p=move(q);
  }
}
string canonical(const G&g,Partition p,vector<int>* order=nullptr){
  p=refine(g,move(p));
  int cl=-1,best=100;
  for(int j=0;j<(int)p.size();j++)if(p[j].size()>1&&(int)p[j].size()<best){cl=j;best=p[j].size();}
  if(cl<0){
    string s;int n=g.n();s.push_back(n);
    if(order){order->clear();for(auto& v:p)order->push_back(v[0]);}
    for(auto&c:p)s.push_back(g.c[c[0]]);
    for(int i=0;i<n;i++){
      unsigned char b=0;int k=0;
      for(int j=0;j<i;j++){
        { int x=p[i][0],y=p[j][0]; b|=(((g.out[x]>>y)&1) | (((g.out[y]>>x)&1)<<1))<<k; }
        k+=2;if(k==8){s.push_back(b);k=0;b=0;}
      }
      if(k)s.push_back(b);
    }
    return s;
  }
  string ans;
  for(int x:p[cl]){
    bool twin=false;
    for(int y:p[cl]){
      if(y==x)break;
      if(g.a[x]==g.a[y]&&g.out[x]==g.out[y]){twin=true;break;}
    }
    if(twin)continue;
    Partition q=p;
    auto &c=q[cl]; c.erase(find(c.begin(),c.end(),x));
    q.insert(q.begin()+cl,{x});
    vector<int> perm;auto t=canonical(g,move(q),order?&perm:nullptr);
    if(ans.empty()||t<ans){ans=move(t);if(order)*order=move(perm);}
  }
  return ans;
}
string key(const G &g,vector<int>* order=nullptr){
  map<int,vector<int>> ps;for(int i=0;i<g.n();i++)ps[g.c[i]].push_back(i);
  Partition p;for(auto&[a,x]:ps)p.push_back(move(x));
  return canonical(g,move(p),order);
}
bool len6(const G &g,int u,int v,int k,U seen){
  if(k==1)return g.a[u]>>v&1;
  U b=g.a[u]&~seen;
  while(b){
    int x=pop(b);
    if(len6(g,x,v,k-1,seen|1ull<<x))return true;
  }
  return false;
}
bool any_window(const G& g,int a,int b,vector<int>* walk=nullptr){
  int xs[9]={a};
  auto f=[&](auto&& f,int u,int d,U seen)->bool{
    if(u==b){
      int len=d+2;
      int sinks=1;
      for(int i=1;i<d;i++)sinks+=((g.out[xs[i-1]]>>xs[i])&1)&&((g.out[xs[i+1]]>>xs[i])&1);
      int l=2*len-sinks,r=3*len-2*sinks;
      bool ok=(l<=8&&8<=r)||(l<=16&&16<=r);
      if(ok&&walk)walk->assign(xs,xs+d+1);
      return ok;
    }
    if(d==8)return false;
    U c=g.a[u]&~seen;
    while(c){int v=pop(c);xs[d+1]=v;if(f(f,v,d+1,seen|1ull<<v))return true;}
    return false;
  };
  return f(f,a,0,1ull<<a);
}
G trim(const G &g,vector<int>* included=nullptr){
  vector<U> used(g.n());
  U live=0;
  for(int i=0;i<g.n();i++)if(g.c[i])live|=1ull<<i;
  U starts=live;
  while(starts){
    int s=pop(starts);int path[9]={s};
    auto dfs=[&](auto&& self,int d,int v,U seen)->void{
      if(d>=1&&(starts>>v&1)){
        for(int i=0;i<d;i++){
          int a=path[i],b=path[i+1];
          used[a]|=1ull<<b;used[b]|=1ull<<a;
        }
      }
      if(d==8)return;
      U c=g.a[v]&~seen;
      while(c){int x=pop(c);path[d+1]=x;self(self,d+1,x,seen|1ull<<x);}
    };
    dfs(dfs,0,s,1ull<<s);
  }
  vector<int> verts,ren(g.n(),-1);
  for(int i=0;i<g.n();i++)if(g.c[i]||used[i]){
    ren[i]=verts.size();verts.push_back(i);
  }
  if(included)*included=verts;
  G r;for(int i:verts){
    U a=0,b=used[i];
    while(b){int j=pop(b);req(ren[j]>=0);a|=1ull<<ren[j];}
    U co=0, bi=used[i]&g.out[i];while(bi){int j=pop(bi);co|=1ull<<ren[j];}
    r.a.push_back(a);r.c.push_back(g.c[i]);r.out.push_back(co);
  }
  return r;
}
unordered_map<string,int> memo;
vector<pair<int,int>> trace;
vector<string> keys;
size_t cap;
size_t deepest=0;
int solve(const G&g){
  string s=key(g);
  auto it=memo.find(s);
  if(it!=memo.end()){
    if(it->second==-1){
      cerr<<"RECURRENCE depth "<<trace.size()<<"\n";
      for(auto [a,b]:trace)cerr<<a<<","<<b<<" ";
      cerr<<"\n";
      return -1;
    }
    return it->second;
  }
  if(memo.size()>=cap)throw runtime_error("state cap");
  memo[s]=-1;
  if(deepest<trace.size()){deepest=trace.size();cerr<<"depth "<<deepest<<" states "<<memo.size()<<"\n";}
  int ans=0;
  for(int a=0;a<g.n();a++)if(g.c[a]){
    for(int b=a+1;b<g.n();b++)if(g.c[b]){
      if(any_window(g,a,b))continue;
      int n=g.n();req(n<63);
      G q=g;q.a.push_back((1ull<<a)|(1ull<<b));q.a[a]|=1ull<<n;q.a[b]|=1ull<<n;
      q.c[a]--;q.c[b]--;q.c.push_back(2);q.out[a]|=1ull<<n;q.out[b]|=1ull<<n;q.out.push_back(0);
      trace.push_back({a,b});int z=solve(trim(q));trace.pop_back();
      if(z<0)return z;
      ans=max(ans,1+z);
    }
  }
  memo[s]=ans;
  return ans;
}
void partition(int n,int lo,vector<int>& v){
 if(n){
  for(int x=lo;x<=n;x++){v.push_back(x);partition(n-x,x,v);v.pop_back();}
  return;
 }
 int m=solve(G{vector<U>(v.size()),v,vector<U>(v.size())});
 for(int i:v)cout<<i<<' ';cout<<": "<<m<<" states "<<memo.size()<<endl;
 if(m<0)exit(0);
}

G decode(const string& k){
  int n=(unsigned char)k[0];G g{vector<U>(n),vector<int>(n),vector<U>(n)};
  for(int i=0;i<n;i++)g.c[i]=(unsigned char)k[1+i];
  int ptr=1+n;
  for(int i=0;i<n;i++){
    for(int j=0;j<i;j++){int t=((unsigned char)k[ptr+j/4]>>(2*(j%4)))&3;if(t){g.a[i]|=1ull<<j;g.a[j]|=1ull<<i;if(t&1)g.out[i]|=1ull<<j;else g.out[j]|=1ull<<i;}}
    ptr+=(i+3)/4;
  }
  req(ptr==(int)k.size());
  return g;
}
void emit(const string& target){
  vector<string> all;
  for(const auto& [k,r]:memo){req(r>=0);all.push_back(k);}
  sort(all.begin(),all.end());
  unordered_map<string,int> ident;
  for(int i=0;i<(int)all.size();i++)ident[all[i]]=i;
  ofstream out(target);
  out<<all.size()<<"\n";
  for(const auto& k:all){
    G g=decode(k);req(key(g)==k);
    out<<g.n()<<" "<<memo.at(k);
    for(int x:g.c)out<<" "<<x;
    for(U x:g.a)out<<" "<<x;
    for(U x:g.out)out<<" "<<x;
    out<<"\n";
  }
  for(const auto& k:all){
    G g=decode(k);int n=g.n();
    vector<vector<int>> rows;
    for(int a=0;a<n;a++)if(g.c[a])for(int b=a+1;b<n;b++)if(g.c[b]){
      vector<int> walk;
      if(any_window(g,a,b,&walk)){vector<int> z{a,b,-1,(int)walk.size()}; z.insert(z.end(),walk.begin(),walk.end()); rows.push_back(move(z));continue;}
      G q=g;q.a.push_back((1ull<<a)|(1ull<<b));q.a[a]|=1ull<<n;q.a[b]|=1ull<<n;
      q.c[a]--;q.c[b]--;q.c.push_back(2);q.out[a]|=1ull<<n;q.out[b]|=1ull<<n;q.out.push_back(0);
      vector<int> included,order;
      G r=trim(q,&included);auto kk=key(r,&order);
      vector<int> row{a,b,ident.at(kk)};
      for(int i:order)row.push_back(included[i]);
      rows.push_back(move(row));
    }
    out<<rows.size();
    for(auto& row:rows){for(auto z:row)out<<" "<<z;}
    out<<"\n";
  }
  out.flush();
  req(out.good());
}

void witness_write(int w, const string& wfile){
  ofstream f(wfile);req(f.good());
  G g{vector<U>(w),vector<int>(w,1),vector<U>(w)};
  vector<int> ids(w);iota(ids.begin(),ids.end(),0);
  int fresh=w;
  for(int rank=memo.at(key(g));rank>0;rank--){
    bool done=false;
    for(int a=0;a<g.n()&&!done;a++)if(g.c[a])for(int b=a+1;b<g.n();b++)if(g.c[b]){
      if(any_window(g,a,b))continue;
      int n=g.n();G q=g;
      q.a.push_back((1ull<<a)|(1ull<<b));q.a[a]|=1ull<<n;q.a[b]|=1ull<<n;
      q.c[a]--;q.c[b]--;q.c.push_back(2);q.out[a]|=1ull<<n;q.out[b]|=1ull<<n;q.out.push_back(0);
      vector<int> included;G r=trim(q,&included);
      if(memo.at(key(r))!=rank-1)continue;
      f<<ids[a]<<" "<<ids[b]<<"\n";
      ids.push_back(fresh++);
      vector<int> next;for(auto x:included)next.push_back(ids[x]);
      ids=move(next);g=move(r);done=true;break;
    }
    req(done);
  }
}
int main(int argc,char** argv){
  int w=argc>1?atoi(argv[1]):7;cap=argc>2?strtoull(argv[2],nullptr,10):500000;
  vector<int> v;try{partition(w,1,v);if(argc>3)emit(argv[3]);if(argc>4)witness_write(w,argv[4]);}catch(const exception&e){cerr<<e.what()<<endl;return 2;}
}
