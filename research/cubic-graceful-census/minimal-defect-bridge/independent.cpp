#include <bits/stdc++.h>
using namespace std;using W=uint64_t;
W B(int i){return 1ull<<i;}
struct Side{
 int n,r;vector<pair<int,int>> es;vector<vector<int>> adj;
 Side(string s){n=s[0]-63;adj.resize(n);int x=0; for(int v=1;v<n;++v)for(int u=0;u<v;++u,++x)
 if(((s[1+x/6]-63)>>(5-x%6))&1){es.push_back({u,v});adj[u].push_back(v);adj[v].push_back(u);}
 r=-1;for(int i=0;i<n;++i)if(adj[i].size()==2){assert(r<0);r=i;}assert(r>=0);}
};
struct Search{
 Side L,H;int M,t,K,part=0;vector<int> h,l;
 uint64_t hi_nodes=0,low_nodes=0, interfaces=0;
 set<tuple<W,W,int>> fail;
 Search(string a,string b):L(a),H(b),M(L.es.size()+H.es.size()+1),h(H.n,-1),l(L.n,-1){}
 bool cross(int u,int v){return ((part>>u)^(part>>v))&1;}
 bool dfsL(W use,W colors,int left){
  ++low_nodes;if(!left)return !colors;
  int v=-1,best=100;vector<pair<int,W>> opts;
  for(int u=0;u<L.n;++u)if(l[u]<0){
   vector<pair<int,W>> o;
   for(int z=0;z<=M;++z)if(!(use&B(z))){W c=colors;bool ok=true;
    for(int w:L.adj[u])if(l[w]>=0){W d=B(abs(z-l[w]));if(!(c&d)){ok=false;break;}c^=d;}
    if(ok)o.push_back({z,c});
   }
   if(o.empty())return false;
   if(int(o.size())<best){best=o.size();v=u;opts=move(o);}
  }
  for(auto [z,c]:opts){l[v]=z;if(dfsL(use|B(z),c,left-1))return true;l[v]=-1;}
  return false;
 }
 bool dfsH(W use,W tops,W defects,int left){
  ++hi_nodes;
  if(!left){
   assert(!tops);
   int r=h[H.r],rr=(2*r<M)?r+t:r-t;
   if(rr<0||rr>M||(use&B(rr)))return false;
   auto key=tuple(use,defects,rr);
   if(fail.count(key))return false;
   ++interfaces;l[L.r]=rr;
   if(dfsL(use|B(rr),((B(t)-1)^1)^defects,L.n-1))return true;
   l[L.r]=-1;fail.insert(key);return false;
  }
  int v=-1,best=100;vector<array<W,3>> opts;
  for(int u=0;u<H.n;++u)if(h[u]<0){
   vector<array<W,3>> o;
   // Bit 1 part is chosen as the upper extreme; reverse all labels is symmetric.
   for(int j=0;j<K;++j){int z=(part>>u&1)?M-j:j;
    if(use&B(z))continue;W c=tops,d=defects;bool ok=true;
    for(int w:H.adj[u])if(h[w]>=0){int j=abs(z-h[w]);W e=B(j);
     if(cross(u,w)){if(!(c&e)){ok=false;break;}c^=e;}
     else {if(j>=t||(d&e)){ok=false;break;}d|=e;}
    }
    if(ok)o.push_back({W(z),c,d});
   }
   if(o.empty())return false;
   if(int(o.size())<best){best=o.size();v=u;opts=move(o);}
  }
  for(auto [z,c,d]:opts){h[v]=z;if(dfsH(use|B(z),c,d,left-1))return true;h[v]=-1;}
  return false;
 }
 bool run(){
  K=0;
  for(part=0;part<(1<<(H.n-1));++part){int k=0;for(auto [u,v]:H.es)k+=cross(u,v);K=max(K,k);}
  t=M-K;assert(M<=2*t);
  for(part=0;part<(1<<(H.n-1));++part){
   vector<pair<int,int>> E;for(auto [u,v]:H.es)if(cross(u,v))E.push_back({u,v});
   if(int(E.size())!=K)continue;
   for(auto [u,v]:E){
    h[u]=(part>>u&1)?M:0;h[v]=M-h[u];
    if(dfsH(B(0)|B(M),(B(M)-1)^(B(t+1)-1),0,H.n-2))return true;
    h[u]=h[v]=-1;
   }
  }
  return false;
 }
};
int main(int argc,char**argv){
 assert(argc==3);Search S(argv[1],argv[2]);bool yes=S.run();
 cout<<(yes?"yes":"no")<<" high="<<S.hi_nodes<<" low="<<S.low_nodes<<" unique_interfaces="<<S.interfaces<<'\n';
 if(yes){for(auto x:S.l)cout<<x<<' ';for(auto x:S.h)cout<<x<<' ';cout<<'\n';}
}
