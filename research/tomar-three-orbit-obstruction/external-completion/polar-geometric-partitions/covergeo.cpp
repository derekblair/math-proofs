#include <bits/stdc++.h>
using namespace std;using W=unsigned __int128;
constexpr int M=520,L=(M+63)/64;using V=array<uint64_t,L>;
W Q[M];V D[M],P[117];int ord[13];uint64_t nodes[14],sol;
int bit(W v){return uint64_t(v)?__builtin_ctzll(uint64_t(v)):64+__builtin_ctzll(uint64_t(v>>64));}
int pop(uint64_t b){return __builtin_popcountll(b);}
void go(W left,V A,int lev){
 ++nodes[lev];if(!left){++sol;for(int j=0;j<lev;j++)cout<<ord[j]<<" ";cout<<"\n";return;}
 int best=M,x=-1;
 for(W z=left;z;z&=z-1){
  int v=bit(z),n=0;
  for(int i=0;i<L&&n<best;i++)n+=pop(A[i]&P[v][i]);
  if(n<best){best=n;x=v;if(!best)return;if(best==1)break;}
 }
 for(int i=0;i<L;i++)for(uint64_t w=A[i]&P[x][i];w;w&=w-1){
  int j=i*64+__builtin_ctzll(w);V B;
  for(int a=0;a<L;a++)B[a]=A[a]&D[j][a];
  ord[lev]=j;go(left^Q[j],B,lev+1);
 }
}
int main(int argc,char**argv){
 int a;for(int i=0;i<M;i++)for(int j=0;j<9;j++){cin>>a;Q[i]|=W(1)<<a;P[a][i/64]|=uint64_t(1)<<(i%64);}
 for(int i=0;i<M;i++)for(int j=0;j<M;j++)if(!(Q[i]&Q[j]))D[i][j/64]|=uint64_t(1)<<(j%64);
 int z=atoi(argv[1]);ord[0]=z;go(((W(1)<<117)-1)^Q[z],D[z],1);
 cerr<<"sol="<<sol<<" nodes:";for(auto x:nodes)cerr<<" "<<x;cerr<<endl;
}
