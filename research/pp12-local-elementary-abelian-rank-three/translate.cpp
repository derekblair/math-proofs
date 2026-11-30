#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Z=__uint128_t;
using G=array<Z,5>;
int IDX[12][12], U[66],V[66],T1[66],T2[66];
int deg[12], pick[11]; vector<int> bins[11]; vector<Z> F,EF[66];
vector<G>P;
int pc(Z m){return __builtin_popcountll((unsigned long long)m)+__builtin_popcountll((unsigned long long)(m>>64));}
int low(Z m){if((unsigned long long)m)return __builtin_ctzll((unsigned long long)m);return 64+__builtin_ctzll((unsigned long long)(m>>64));}
void factor(int k,Z z){
 if(k==11){F.push_back(z);return;}
 for(auto e:bins[k]){
  int u=U[e],v=V[e];
  if(deg[u]<2&&deg[v]<2){
   ++deg[u];++deg[v];factor(k+1,z|((Z)1<<e));--deg[u];--deg[v];
  }
 }
}
G seq;
void cover(Z rem,int depth){
 if (!rem){assert(depth==5 && P.size()<20000);P.push_back(seq);return;}
 for(Z f:EF[low(rem)])if((f&rem)==f){seq[depth]=f;cover(rem^f,depth+1);}
}
Z sh(Z x,const int T[66]){
 Z y=0;while(x){int k=low(x);x&=x-1;y|=(Z)1<<T[k];}return y;
}
G sh(G x,const int T[66]){for(auto &a:x)a=sh(a,T);return x;}
bool ok(const G &g,const G &h){
 int cols=0;
 for(Z x:g){
  int hit=0;
  for(int i=0;i<5;++i){
   int c=pc(x&h[i]);
   if(c==1)hit|=1<<i;
   else if(c!=2)return false;
  }
  if(!hit||(hit&(hit-1))||(hit&cols))return false;
  cols|=hit;
 }
 return true;
}
int move(int u,int d){return (u>=4&&u<8)?u:(u^d);}
int main(){
 int k=0;
 for(int u=0;u<12;++u)for(int v=u+1;v<12;++v){IDX[u][v]=IDX[v][u]=k;U[k]=u;V[k++]=v;}
 int N=877;
 for(int c=0;c<N;++c){
  int ty;cin>>ty;assert(cin&&0<=ty&&ty<10);
  int P1[12],P2[12];for(int &x:P1)cin>>x;for(int &x:P2)cin>>x;
  assert(P1[0]==1&&P2[0]==2);
  for(int i=0;i<66;++i){T1[i]=IDX[P1[U[i]]][P1[V[i]]];T2[i]=IDX[P2[U[i]]][P2[V[i]]];}
  for(int i=0;i<11;++i){
   bins[i].clear(); int used=0;
   for(int e=0;e<6;++e){
    int u,v;cin>>u>>v;assert(u<v&&v<12 && (used&(1<<u|1<<v))==0);used|=(1<<u)|(1<<v);
    if(u!=0&&v!=0)bins[i].push_back(IDX[u][v]);
   }
  }
  F.clear(); P.clear(); factor(0,0);
  for(auto &d:EF)d.clear();
  Z all=0;for(int i=0;i<66;++i)if(U[i]&&V[i])all|=(Z)1<<i;
  for(Z z:F)for(Z r=z;r;r&=r-1)EF[low(r)].push_back(z);
  cover(all,0);
  int n=P.size();
  vector<G>Q,R;for(auto p:P){Q.push_back(sh(p,T1));R.push_back(sh(p,T2));}
  vector<vector<int>> links(n);
  int np=0, nw=0, ns=0;
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(ok(P[i],Q[j])){links[i].push_back(j);++np;}
  vector<vector<int>> inv(n);
  for(int i=0;i<n;++i)for(int j:links[i])inv[j].push_back(i);
  for(int j=0;j<n;++j)if(!inv[j].empty())for(int k=0;k<n;++k)if(ok(Q[j],R[k]))
   for(int i:inv[j]){++nw;if(ok(P[i],R[k]))++ns;}
  cout<<c<<' '<<F.size()<<' '<<n<<' '<<np<<' '<<nw<<' '<<ns<<endl;
 }
}
