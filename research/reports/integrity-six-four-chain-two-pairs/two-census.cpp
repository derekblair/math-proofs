#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using W=uint64_t; using P=vector<W>;
W bit(int i){return W(1)<<i;}
int pop(W& w){int i=__builtin_ctzll(w);w&=w-1;return i;}
int pc(W w){return __builtin_popcountll(w);}
struct Poset{P p; vector<int> mate;};
void close(P &p){int n=p.size();for(int k=0;k<n;k++)for(int j=0;j<n;j++)if(p[j]&bit(k))p[j]|=p[k];}
Poset add(const Poset& a,const P& b){
 Poset c=a;int n=a.p.size();
 auto lift=[&](W v){return (v&15)|((v&~15)<<(n-4));};
 for(int i=0;i<4;i++)c.p[i]|=lift(b[i]);
 for(int i=4;i<(int)b.size();i++)c.p.push_back(lift(b[i]));
 if(b.size()==5)c.mate.push_back(-1);
 else {c.mate.push_back(n+1);c.mate.push_back(n);}
 close(c.p);
 return c;
}
uint64_t rankcalls=0,forcedno=0,searchedno=0,unknown=0,ranknodes=0;
bool possible(const Poset& R,int cap,int q=-1){
 ++rankcalls;
 int n=R.p.size(); const P& P0=R.p;const auto& ma=R.mate;
 auto lt=[&](int a,int b){return bool(P0[b]&bit(a));};
 P U(n);
 for(int x=0;x<n;x++)for(W w=P0[x];w;)U[pop(w)]|=bit(x);
 P edges=P0;
 for(int j=1;j<4;j++)edges[j]|=bit(j)-1; // conform to the chosen anchor-majority order
 for(int u=4;u<n;u++)for(int v=4;v<n;v++)
  if(u!=v&&!P0[u]&&!U[v])edges[v]|=bit(u);
 if(q>=0){
  for(int i=4;i<n;i++)if(ma[i]<0){
   if(q<4&&!P0[i]&&(U[i]&15))edges[q]|=bit(i);
   if(q>0&&!U[i]&&(P0[i]&15))edges[i]|=bit(q-1);
  }
 }

 vector<array<int,3>> T;
 for(int u=4;u<n;u++)for(int v=4;v<n;v++)if(u!=v&&!lt(u,v)&&!lt(v,u)){
  W o=(U[u]&~U[v])&15, pred=(P0[v]&~P0[u])&15;
  if(ma[u]>=0&&lt(u,ma[u])&&!lt(v,ma[u]))o|=bit(ma[u]);
  if(ma[v]>=0&&lt(ma[v],v)&&!lt(ma[v],u))pred|=bit(ma[v]);
  if(!o&&!pred)edges[u]|=bit(v);
  else if(pc(o)==1&&!pred)T.push_back({u,v,pop(o)});
  else if(pc(pred)==1&&!o)T.push_back({pop(pred),u,v});
 }
 bool changed=true;
 while(changed){
  close(edges);changed=false;
  for(int x=0;x<n;x++)if(edges[x]&bit(x)){++forcedno;return false;}
  for(auto [a,b,c]:T){
   if((edges[b]&bit(a))&&(edges[c]&bit(b))){++forcedno;return false;}
   if((edges[b]&bit(a))&&!(edges[b]&bit(c))){edges[b]|=bit(c);changed=true;}
   if((edges[c]&bit(b))&&!(edges[a]&bit(b))){edges[a]|=bit(b);changed=true;}
  }
 }
 if(T.empty())return true;
 vector<vector<pair<W,W>>> midpoint(n);
 for(auto [a,b,c]:T)midpoint[b].emplace_back(bit(a),bit(c));
 const W full=bit(n)-1;
 int nodes=0;
 auto dfs=[&](auto&& self,W S,W blocked)->int{
  if(++nodes>cap)return 2;
  if(S==full)return 1;
  for(W M=full&~S&~blocked;M;){
   int i=pop(M); if(edges[i]&~S)continue;
   W B=blocked;
   for(auto [a,c]:midpoint[i])if(S&a)B|=c&~S;
   int r=self(self,S|bit(i),B);
   if(r)return r;
  }
  return 0;
 };
 int x=dfs(dfs,0,0);
 ranknodes+=nodes;
 if(x==2)++unknown;
 if(!x)++searchedno;
 return x!=0;
}
int main(int argc,char**argv){
 if(argc<4)return 2;
 int shape=stoi(argv[1]),first=stoi(argv[2]),stop=stoi(argv[3]);
 const int minimum=argc>5?stoi(argv[5]):7;
 assert(0<=minimum&&minimum<=7);
 assert(shape==0||shape==11);
 ifstream in("input-"+to_string(shape)+".txt"), edge("pairs-"+to_string(shape)+".txt");
 int n;in>>n;vector<P>T(n);
 for(auto& x:T){int k;in>>k;x.resize(k);for(auto& y:x)in>>y;}
 int singles=count_if(T.begin(),T.end(),[](const P& t){return t.size()==5;});
 auto detached=[&](int t){for(int i=0;i<4;i++)if(T[t][i]&~15)return false;return !(T[t][4]&15)&&!(T[t][5]&15);};
 vector<array<bool,256>> related(n);
 for(int a,b;edge>>a>>b;){related[a][b]=true;related[b][a]=true;}
 auto signature=[&](int i){const auto& p=T[i];return pair<W,W>{p[4]&15,(W(p[0]>>4&1))|(W(p[1]>>4&1)<<1)|(W(p[2]>>4&1)<<2)|(W(p[3]>>4&1)<<3)};};
 uint64_t visited=0,terminal=0;
 array<uint64_t,17> hist{};
 for(int a=first;a<stop&&a<n;a++)if(T[a].size()==6&&!detached(a))for(int b=a+1;b<n;b++)if(T[b].size()==6&&!detached(b)&&related[a][b]){
  P support(4);for(int i=0;i<4;i++)support[i]=T[0][i]&15;
  Poset root{support,vector<int>(4,-1)};root=add(add(root,T[a]),T[b]);
  if(!possible(root,900))continue;
  W S=0;for(int c=0;c<singles;c++)if(related[c][a]&&related[c][b])S|=bit(c);
  for(int q=0;q<5;q++){
   array<W,30> neigh{};
   auto bucket=[&](int k){
    auto [d,u]=signature(k);assert(d||u);
    if(!d)return min(q,__builtin_ctzll(u));
    if(!u)return 5+min(4-q,__builtin_clzll(d)-60);
    return 10+4*(63-__builtin_clzll(d))+__builtin_ctzll(u);
   };
   for(int i=0;i<singles;i++)for(int j=i+1;j<singles;j++)if(related[i][j]){
    auto [d,u]=signature(i);auto [D,U]=signature(j);
    int ab=pc(u&~U)+pc(D&~d),ba=pc(U&~u)+pc(d&~D);
    if(bucket(i)!=bucket(j)||max(ab,ba)>=2)neigh[i]|=bit(j);
   }
   auto dfs=[&](auto&&self, const Poset& R,W M,int k,int which)->void{
    ++visited;
    if(k+pc(M)<minimum)return;
    // Only in the chosen majority-order q cohort: at least one lower singleton
    // attains q (if q>0); others may be before no more than q anchors.
    if(k>=minimum&&(q==0||(which&1))){
      ++terminal;hist[k]++;
      if(argc>4){
       cout<<a<<" "<<b<<" "<<q;for(auto v:R.p)cout<<" "<<v;cout<<"\n";
      }
    }
    while(M){
     int j=pop(M);
     auto C=add(R,T[j]);
     if(possible(C,900,q)){
      auto [d,u]=signature(j);
      self(self,C,M&neigh[j],k+1,which|unsigned(!d&&u&&__builtin_ctzll(u)>=q));
     }
     if(k+pc(M)<minimum)break;
    }
   };
   dfs(dfs,root,S,0,0);
  }
 }
 cerr<<"first "<<first<<" stop "<<stop<<" visited "<<visited<<" terminal "<<terminal<<" ranks "<<rankcalls<<" forced-no "<<forcedno<<" searched-no "<<searchedno<<" unknown "<<unknown<<" rank-nodes "<<ranknodes<<"\n";
 for(int k=0;k<17;k++)if(hist[k])cerr<<"size "<<k<<" count "<<hist[k]<<"\n";
}
