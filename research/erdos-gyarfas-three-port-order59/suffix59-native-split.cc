#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <algorithm>
#include <numeric>
#include <bit>
#include <unordered_set>
using namespace std;
static constexpr int N=59;
static constexpr uint64_t vb(int j){return uint64_t(1)<<j;}
struct Stats { long long cap=300000,seeds=0,nodes=0,lookups=0,memoHits=0,transfers=0,frontiers=0,doneFrontiers=0,subLo=0,subHi=0; int cutDepth=-1; bool capped=false,found=false; vector<pair<int,int>> hit; vector<int> marks; };
struct Solver{
 Stats &st;
 array<array<int,3>,N> G{};
 array<int,N> d{};
 array<bool,N> marked{};
 int tier=3;
 vector<pair<int,int>> E;
 vector<int>P,X,L,Y,src,dst,rem,need;
 vector<uint32_t> opt;
 array<int,N> toDst{};
 unordered_set<string> dead;
 string signature(uint32_t todo){
  string key;
  auto save=[&](uint32_t x){for(int i=0;i<3;++i)key.push_back(char((x>>(8*i))&255));};
  save(todo);
  vector<uint32_t> ext;
  for(int i=0;i<int(src.size());++i)if(!(todo&(uint32_t(1)<<i))){
   const int u=src[i];uint32_t m=0;
   for(int j=0;j<d[u];++j){
    int a=toDst[G[u][j]];
    if(a>=0)m|=uint32_t(1)<<a;
   }
   if(i<int(L.size()))save(m);else ext.push_back(m);
  }
  sort(ext.begin(),ext.end());for(auto m:ext)save(m);
  return key;
 }
 struct Path { int v; uint64_t mask; };
 array<Path,192> halves{};
 array<int,N> heads{};
 array<int,192> links{};
 int nh=0;
 struct Frame{
  uint64_t have=0;
  array<uint64_t,N> seen{},allow{};
  array<array<int,N>,N> D{};
  void reset(){have=0;seen.fill(0);}
 };
 vector<Frame> F;
 explicit Solver(Stats &s):st(s),F(90){}
 bool path_dfs(int u,int v,int t,uint64_t seen,const array<int,N>& dist){
  if(dist[u]<0||t+dist[u]>15)return false;
  if(u==v)return t==3||t==7||t==15;
  if(t==15)return false;
  seen|=vb(u);
  for(int i=0;i<d[u];++i){int w=G[u][i];if(!(seen&vb(w))&&path_dfs(w,v,t+1,seen,dist))return true;}
  return false;
 }
 bool short_dfs(int u,int v,int t,uint64_t seen){
  if(u==v)return t==3||t==7;
  if(t==7)return false;
  seen|=vb(u);
  for(int i=0;i<d[u];++i){int w=G[u][i];if(!(seen&vb(w))&&short_dfs(w,v,t+1,seen))return true;}
  return false;
 }
 void left(int u,int t,uint64_t seen,int forbid){
  if(t==7){if(nh>=192)throw runtime_error("degree path bound");halves[nh]={u,seen};links[nh]=heads[u];heads[u]=nh++;return;}
  seen|=vb(u);
  for(int i=0;i<d[u];++i){int w=G[u][i];if(w!=forbid&&!(seen&vb(w)))left(w,t+1,seen,forbid);}
 }
 bool right(int u,int t,uint64_t seen,int forbid){
  if(t==8){for(int j=heads[u];j>=0;j=links[j])if(!(halves[j].mask&seen))return true;return false;}
  seen|=vb(u);
  for(int i=0;i<d[u];++i){int w=G[u][i];if(w!=forbid&&!(seen&vb(w))&&right(w,t+1,seen,forbid))return true;}
  return false;
 }
 void distances(int v,array<int,N>&dist){
  array<int,N> q; dist.fill(-1); dist[v]=0;q[0]=v;
  for(int x=0,n=1;x<n;++x){
   int w=q[x];if(dist[w]>=15)continue;
   for(int j=0;j<d[w];++j){int a=G[w][j];if(dist[a]<0){dist[a]=dist[w]+1;q[n++]=a;}}
  }
 }
 bool safe(int u,int v){
  if(!d[u]||!d[v])return true;
  ++st.lookups;
  auto &f=F.at(E.size());const auto b=vb(v);
  if(f.seen[u]&b)return bool(f.allow[u]&b);
  if(!(f.have&b)){distances(v,f.D[v]);f.have|=b;}
  const bool yes=determine(u,v,f.D[v]);
  f.seen[u]|=b;
  if(yes)f.allow[u]|=b;else f.allow[u]&=~b;
  return yes;
 }
 bool determine(int u,int v,const array<int,N>& dist){
  if(dist[u]<0)return true;
  if(dist[u]==3||dist[u]==7||dist[u]==15)return false;
#ifdef MITM
  if(dist[u]<=9){
   if(short_dfs(u,v,0,0))return false;
   nh=0;heads.fill(-1);left(u,0,0,v);
   return !(nh&&right(v,0,0,u));
  }
#endif
  return !path_dfs(u,v,0,0,dist);
 }
 bool append(int u,int v){
  if(!safe(u,v))return false;
  if(d[u]>=3||d[v]>=3)throw runtime_error("degree overflow");
  G[u][d[u]++]=v;G[v][d[v]++]=u;E.emplace_back(u,v);F.at(E.size()).reset();return true;
 }
 void pop(int u,int v){
  if(G[u][--d[u]]!=v||G[v][--d[v]]!=u)throw runtime_error("undo");
  E.pop_back();
 }
 void fixed(int u,int v){if(!append(u,v))throw runtime_error("fixed core");}
 static int bin(int n,int k){if(n<k)return 0;if(k==1)return n;if(k==2)return n*(n-1)/2;if(k==3)return n*(n-1)*(n-2)/6;throw runtime_error("demand");}
 bool eligible_ring_vertex(int v)const{return !marked[v]&&d[v]==3;}
 bool check_ring(const array<int,6>&Q,uint64_t in){
  array<int,6>L1{};uint64_t S=0;
  for(int j=0;j<6;j++){
   int one=-1;
   for(int r=0;r<d[Q[j]];++r){
    int u=G[Q[j]][r];
    if(in&vb(u))continue;
    if(one>=0)return false;
    one=u;
   }
   if(one<0||marked[one]||(S&vb(one)))return false;
   L1[j]=one;S|=vb(one);
  }
  int t=0;
  for(int v=0;v<N;++v)if(marked[v]){
   if(d[v]!=2)return false; // Need exact fixed neighborhoods of all ports.
   bool near=false;
   for(int z=0;z<2;++z)if(S&vb(G[v][z]))near=true;
   if(near)++t;
  }
  // This binary is a conditional control for a t=3 seed only.
  return t<tier;
 }
 bool scan_ring(int u,int n,uint64_t in,array<int,6>&Q){
  if(n==6){
   for(int j=0;j<d[u];++j)if(G[u][j]==Q[0])return check_ring(Q,in);
   return false;
  }
  for(int j=0;j<d[u];++j){
   int v=G[u][j];
   if(!(in&vb(v))&&eligible_ring_vertex(v)){
    Q[n]=v;
    if(scan_ring(v,n+1,in|vb(v),Q))return true;
   }
  }
  return false;
 }
 bool lower_t(int p){
  for(int v=0;v<N;++v)if(marked[v]&&d[v]!=2)return false;
  uint64_t toCheck=vb(src[p]);
  for(int j=0;j<need[p];++j)toCheck|=vb(E[E.size()-1-j].second);
  for(uint64_t x=toCheck;x;x&=x-1){
   int u=countr_zero(x);
   if(eligible_ring_vertex(u)){
    array<int,6> Q{};Q[0]=u;
    if(scan_ring(u,1,vb(u),Q))return true;
   }
  }
  return false;
 }
 bool choose(uint32_t todo,int p,uint32_t a,int n){
  if(n==0){
#ifdef TRANSFER
   if(lower_t(p)){++st.transfers;return false;}
#endif
   return dfs(todo);
  }
  while(popcount(a)>=n){
   const int k=countr_zero(a);a&=a-1;
   const int u=src[p],v=dst[k];
   bool earlier=false;
   if(k>=int(P.size())&&!d[v])for(int x:X){if(x>=v)break;if(!d[x]&&marked[x]==marked[v]){earlier=true;break;}}
   if(earlier||!rem[k]||!append(u,v))continue;
   --rem[k];if(choose(todo,p,a,n-1))return true;++rem[k];pop(u,v);
  }
  return false;
 }
 bool dfs(uint32_t todo){
  const int nsrc=int(src.size()),nl=int(L.size());
  const int completed=nsrc-popcount(todo);
  if(st.cutDepth>=0&&completed<=st.cutDepth){
   if(completed==st.cutDepth){
    const long long k=st.frontiers++;
    if(k<st.subLo||k>=st.subHi)return false;
    dead.clear();
    const bool stop=dfs_uncached(todo);
    if(!stop)++st.doneFrontiers;
    return stop;
   }
   return dfs_uncached(todo);
  }
  if(nsrc-nl-popcount(todo>>nl)<2)return dfs_uncached(todo);
  auto k=signature(todo);
  if(dead.contains(k)){++st.memoHits;return false;}
  const bool stop=dfs_uncached(todo);
  if(!stop&&dead.size()<200000)dead.insert(move(k));
  return stop;
 }
 bool dfs_uncached(uint32_t todo){
  if(++st.nodes>=st.cap){st.capped=true;return true;}
  if(!todo){
   for(int x:rem)if(x!=0)throw runtime_error("incomplete");
   st.found=true;st.hit=E;for(int i=0;i<N;++i)if(marked[i])st.marks.push_back(i);return true;
  }
  int p=-1,best=10000000;
  uint32_t chosen=0,live=0;
  for(int i=0;i<int(rem.size());++i)if(rem[i])live|=uint32_t(1)<<i;
  for(uint32_t t=todo;t;t&=t-1){
   int i=countr_zero(t);uint32_t avail=opt[i]&live;
   if(popcount(avail)<need[i])return false;
   for(uint32_t a=avail;a;a&=a-1){
    int j=countr_zero(a);if(!safe(src[i],dst[j]))avail&=~(uint32_t(1)<<j);
   }
   const int s=bin(popcount(avail),need[i]);
   if(!s)return false;
   if(s<best){best=s;p=i;chosen=avail;}
   if(best==1)break;
  }
  return choose(todo&~(uint32_t(1)<<p),p,chosen,need[p]);
 }
 bool solve(int ml,int mr,const vector<int>& a,const vector<int>& b){
  for(int i=0;i<6;++i){fixed(i,(i+1)%6);fixed(i,6+i);}
  fixed(6,9);
  int k=12;vector<int> B[6],bp,bm;
  for(int i=0;i<6;++i)for(int j=0;j<(i%3==0?1:2);++j){B[i].push_back(k);(i%2?bm:bp).push_back(k);++k;}
  for(int i=0;i<6;++i)for(int x:B[i])fixed(6+i,x);
  for(int i=0;i<ml;++i)fixed(B[1][i],B[2][i]);
  for(int i=0;i<mr;++i)fixed(B[4][i],B[5][i]);
  for(int j:a)marked[bp[j]]=true;
  for(int x:bm)while(d[x]<3){P.push_back(k);fixed(x,k++);}
  for(int x:bp)while(d[x]<(marked[x]?2:3)){L.push_back(k);fixed(x,k++);}
  const int e=ml+mr,t=int(a.size());
  tier=t;
  if(int(P.size())!=10-e||int(L.size())!=10-e-t)throw runtime_error("geometry");
  for(int j=0;j<e+9;++j)X.push_back(k++);
  for(int j=0;j<e+8+t;++j)Y.push_back(k++);
  if(k!=N)throw runtime_error("order");
  dst=P;dst.insert(dst.end(),X.begin(),X.end());
  src=L;src.insert(src.end(),Y.begin(),Y.end());
  for(int j:b)marked[dst[j]]=true;
  toDst.fill(-1);for(int i=0;i<int(dst.size());++i)toDst[dst[i]]=i;
  for(int x:dst)rem.push_back((marked[x]?2:3)-d[x]);
  for(int x:src)need.push_back(3-d[x]);
  if(accumulate(rem.begin(),rem.end(),0)!=accumulate(need.begin(),need.end(),0))throw runtime_error("capacity");
  for(int u:src){
   uint32_t m=0;
   for(int j=0;j<int(dst.size());++j)
     if(rem[j]>0&&find(G[u].begin(),G[u].begin()+d[u],dst[j])==G[u].begin()+d[u]&&safe(u,dst[j]))m|=uint32_t(1)<<j;
   opt.push_back(m);
  }
  return dfs((uint32_t(1)<<src.size())-1);
 }
};
void choose_n(int n,int k,int at,vector<int>& aa,vector<vector<int>>& out){
 if(!k){out.push_back(aa);return;}
 for(;at+k<=n;++at){aa.push_back(at);choose_n(n,k-1,at+1,aa,out);aa.pop_back();}
}
int main(int argc,char**argv){
 if(argc<6)return 2;
 const int ml=stoi(argv[1]),mr=stoi(argv[2]),t=stoi(argv[3]),lo=stoi(argv[4]),hi=stoi(argv[5]);
 if(ml<0||ml>2||mr<0||mr>2||t<0||t>3||lo<0||hi<lo)return 2;
#ifdef TRANSFER
 if(t==0)return 2;
#endif
 Stats st;if(argc>6)st.cap=stoll(argv[6]);
 if(argc>7){
  if(argc!=10)return 2;
  st.cutDepth=stoi(argv[7]);st.subLo=stoll(argv[8]);st.subHi=stoll(argv[9]);
  if(st.cutDepth<0||st.cutDepth>17||st.subLo<0||st.subHi<st.subLo||hi-lo!=1)return 2;
 }
 vector<int> A;vector<vector<int>> aa,bb;choose_n(5,t,0,A,aa);choose_n(19,3-t,0,A,bb);
 int ord=0;bool stop=false;
 for(const auto&a:aa)for(const auto&b:bb){
  const int h=10-ml-mr;int j=0;bool yes=true;
  for(int x:b)if(x>=h&&x!=h+j++){yes=false;break;}
  if(!yes)continue;
  const int id=ord++; if(stop||id<lo||id>=hi)continue;
  ++st.seeds;
  Solver s(st);stop=s.solve(ml,mr,a,b);
 }
 cout<<"{\"seeds\":"<<st.seeds<<",\"nodes\":"<<st.nodes<<",\"lookups\":"<<st.lookups
     <<",\"rows\":[{\"mL\":"<<ml<<",\"mR\":"<<mr<<",\"t\":"<<t<<",\"ordinal\":"<<ord<<",\"first\":"<<lo
     <<",\"past\":"<<min(hi,ord)<<",\"seeds\":"<<st.seeds<<",\"nodes\":"<<st.nodes<<",\"lookups\":"<<st.lookups
     <<"}],\"witness\":";
 if(st.found){
  cout<<"{\"marks\":[";for(size_t i=0;i<st.marks.size();++i)cout<<(i?",":"")<<st.marks[i];
  cout<<"],\"E\":[";for(size_t i=0;i<st.hit.size();++i)cout<<(i?",":"")<<'['<<st.hit[i].first<<','<<st.hit[i].second<<']';cout<<"]}";
 } else cout<<"null";
 cout<<",\"frontiers\":"<<st.frontiers<<",\"doneFrontiers\":"<<st.doneFrontiers<<",\"transfers\":"<<st.transfers<<",\"memoHits\":"<<st.memoHits<<",\"capped\":"<<(st.capped?"true":"false")<<"}\n";
 return stop?1:0;
}
