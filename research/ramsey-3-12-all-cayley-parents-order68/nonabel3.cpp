#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using U=unsigned __int128;
using V=uint64_t;
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(x>>64);}
int ctz(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll(x>>64);}
constexpr int n=68,p=17,r=15,m=MCLS,dmax=15;
const U all=(U(1)<<n)-1;
V D,doub[54],T[54][54]; int cls[68],sz[54]; U clsBits[54],adj[68];
size_t cand=0,nodes=0,maxima=0;
U layer;int layerstop; V layerclasses;
int acts[4];
int plus(int a,int b){return 4*((a/4+acts[a%4]*(b/4))%p) + (KLEIN?((a%4)^(b%4)):(a+b)%4);}
int neg(int a){for(int i=0;i<n;i++)if(plus(a,i)==0)return i;assert(0);}
bool ind(U P,int k){
 if(!k)return true;
 while(pop(P)>=k){U x=P&-P;P^=x;if(ind(P&~adj[ctz(x)],k-1))return true;}
 return false;
}
bool avoid_layer(V S){
 U R=0;for(V Q=S;Q;Q&=Q-1)R|=clsBits[ctz(Q)];
 for(U Q=layer;Q;Q&=Q-1){
  int i=ctz(Q);adj[i]=0;
  for(U Z=R;Z;Z&=Z-1)adj[i]|=U(1)<<plus(i,ctz(Z));
 }
 return !ind(layer&~(R|1),14);
}
void go(V S,V P,int d){
 ++nodes;
 bool max=true;
 for(V Q=D^S;Q;Q&=Q-1){
  int j=ctz(Q);
  if(doub[j]&S)continue;
  V Z=S;while(Z&&!(T[j][ctz(Z)]&S))Z&=Z-1;
  if(!Z){max=false;break;}
 }
 if(max){
  ++maxima;
  U R=0;for(V Q=S;Q;Q&=Q-1)R|=clsBits[ctz(Q)];
  for(int i=0;i<n;i++){
   adj[i]=0;
   for(U Z=R;Z;Z&=Z-1)adj[i]|=U(1)<<plus(i,ctz(Z));
  }
  if(!ind(all&~(R|1),14)){
   ++cand;printf("possible %llu\n",(unsigned long long)S);
  }
 }
 bool checked=false;
 while(P){V x=P&-P;P^=x;int i=ctz(x);
  if(i>layerstop&&!(S&~layerclasses)&&!checked){if(!avoid_layer(S))break;checked=true;}
  if(d+sz[i]>dmax)continue;
  V Q=P&~doub[i];for(V K=S;K;K&=K-1)Q&=~T[i][ctz(K)];
  go(S|x,Q,d+sz[i]);
 }
}
int main(){
 acts[0]=1;for(int i=1;i<4;i++)acts[i]=(acts[i-1]*ACT)%p;
 int j=0;
 for(int q=0;q<2;q++){
  for(int i=1;i<n;i++)if((i&1)==q&&!cls[i]){
   ++j;cls[i]=cls[neg(i)]=j;clsBits[j]=(U(1)<<i)|(U(1)<<neg(i));sz[j]=pop(clsBits[j]);
  }
  if(q==0)layerstop=j;
 }
 for(int i=0;i<n;i+=2)layer|=U(1)<<i;
 layerclasses=(V(2)<<layerstop)-2;
 assert(j==m);D=(V(2)<<m)-2;
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){
  int a=cls[i],b=cls[j],c=cls[plus(neg(i),j)];
  if(a==b&&b==c)D&=~(V(1)<<a);
  else if(a==b||a==c||b==c){
   int x=a==b||a==c?a:b,y=a==b?c:a==c?b:a;
   doub[x]|=V(1)<<y;doub[y]|=V(1)<<x;
  }else{
   T[a][b]|=V(1)<<c;T[b][a]|=V(1)<<c;T[a][c]|=V(1)<<b;T[c][a]|=V(1)<<b;T[b][c]|=V(1)<<a;T[c][b]|=V(1)<<a;
  }
 }
 go(0,D,0);
 printf("n=%d degree cap %d candidates %zu maximal %zu nodes %zu\n",n,dmax,cand,maxima,nodes);
}
