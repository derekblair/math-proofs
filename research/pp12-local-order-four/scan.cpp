#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Z=__uint128_t;
using G=array<Z,5>;
int IDX[12][12], U[66],V[66],T[66];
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
Z sh(Z x){
 Z y=0;while(x){int k=low(x);x&=x-1;y|=(Z)1<<T[k];}return y;
}
G sh(G x){for(auto &a:x)a=sh(a);return x;}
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
int ty;
int move1(int u){
 if(u<8 || ty==0)return (u/4)*4+(u+1)%4;
 if(ty==1 || (ty==2 && u<10))return u^1;
 return u;
}
int main(){
 int k=0;
 for(int u=0;u<12;++u)for(int v=u+1;v<12;++v){IDX[u][v]=IDX[v][u]=k;U[k]=u;V[k++]=v;}
 int N=1016;
 for(int c=0;c<N;++c){
  cin>>ty;assert(cin && 0<=ty && ty<4);
  for(int i=0;i<66;++i)T[i]=IDX[move1(U[i])][move1(V[i])];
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
  vector<G>Q,R;for(auto p:P){Q.push_back(sh(p));R.push_back(sh(Q.back()));}
  vector<vector<int>> links(n);
  int np=0, nw=0, ns=0;
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(ok(P[i],Q[j])){links[i].push_back(j);++np;}
  for(int i=0;i<n;++i)for(int j:links[i])for(int k:links[j]){++nw;if(ok(P[i],R[k]))++ns;}
  cout<<c<<' '<<F.size()<<' '<<n<<' '<<np<<' '<<nw<<' '<<ns<<endl;
 }
}
