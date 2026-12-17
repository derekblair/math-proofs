#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
U m[62],all_;int n,L,cl[62],u0,u1;string G;
uint64_t totalTrees[16],noFlow[16],numGraphs, graphTrees;
U leafstate(int v,int col,int k){return U(1)<<(cl[v]==k-1?0:col<<(2*cl[v]));}
U conv(U A,U B){
 U x=0;
 for(;A;A&=A-1){
  int a=countr_zero(A);
  for(U T=B;T;T&=T-1)x|=U(1)<<(a^countr_zero(T));
 }
 return x;
}
array<U,4> dp(int a,int p,int k,U B){
 if(B>>a&1)return {0,leafstate(a,1,k),leafstate(a,2,k),leafstate(a,3,k)};
 U r=m[a];if(p>=0)r&=~(U(1)<<p);
 if(a==u0)r&=~(U(1)<<u1);if(a==u1)r&=~(U(1)<<u0);
 int b=countr_zero(r);r&=r-1;
 auto x=dp(b,a,k,B);
 array<U,4> y{};
 if(!r){if(a!=u1)abort();y[1]=1;}
 else{
 int c=countr_zero(r);if(r&(r-1))abort();
 y=dp(c,a,k,B);
 }
 return {0,conv(x[2],y[3])|conv(x[3],y[2]),conv(x[1],y[3])|conv(x[3],y[1]),conv(x[1],y[2])|conv(x[2],y[1])};
}
bool nz4(U B,int k){return dp(u0,-1,k,B)[1]&1;}
void visit(U A){
 U B=all_^A,R=B;int k=0;
 while(R){
  U Z=0,RQ=R&-R;
  while(RQ){
   int a=countr_zero(RQ);U p=U(1)<<a;RQ-=p;
   if(Z&p)continue;
   Z|=p;cl[a]=k;RQ|=m[a]&B&~Z;
  }
  R&=~Z;k++;
 }
 if(k>4)abort();
 totalTrees[k]++;graphTrees++;
 if(nz4(B,k))return;
 noFlow[k]++;
 cout<<"WITNESS "<<G<<" n "<<n<<" tree "<<hex<<A<<dec<<" k "<<k<<" graph-index "<<numGraphs<<"\n";
 cout<<"cycle extra edge "<<u0<<" "<<u1<<endl;
 exit(0);
}
void rec(U selected,U frontier,U forbidden,int sz){
 if(sz==n-L){visit(selected);return;}
 U R=frontier&~forbidden;
 while(R){
  int v=countr_zero(R);U bit=U(1)<<v;
  R^=bit;U extra=m[v]&~selected;
  if(!(extra&frontier))rec(selected|bit,(frontier^bit)|extra,forbidden,sz+1);
  forbidden|=bit;
 }
}
void base(U A,int u,int v,int length){
 if(v!=u){
  if(length>=n-L)return;
  U P=m[v]&~A&~((U(1)<<(u+1))-1);
  while(P){
   int w=countr_zero(P);U p=U(1)<<w;P^=p;
   U links=m[w]&A&~(U(1)<<v);
   if(!links)base(A|p,u,w,length+1);
   else if(links==(U(1)<<u) && length+1>=4 && length+1<=n-L){
    // Reversal canonicality: the traversed first neighbor of u is the
    // only neighbor of u already in A (the closing w is still outside).
    if(countr_zero(m[u]&A)>w)continue;
    U D=A|p, F=0;
    for(U Q=D;Q;Q&=Q-1){
     int a=countr_zero(Q);U R=m[a]&~D;
     if(R&F)goto fail;
     F|=R;
    }
    u0=u;u1=w;rec(D,F,0,length+1);
    fail:;
   }
  }
 }else{
  U P=m[u]&~((U(1)<<(u+1))-1);
  while(P){int b=countr_zero(P);P&=P-1;base(A|(U(1)<<b),u,b,2);}
 }
}
void parse(){
 n=G[0]-63; if(n<4||n>=62)abort();
 L=n/2;all_=(U(1)<<n)-1;
 for(int i=0;i<n;i++)m[i]=0;
 for(int j=1,z=0;j<n;j++)for(int i=0;i<j;i++,z++)
  if((G[1+z/6]-63)>>(5-z%6)&1){m[i]|=U(1)<<j;m[j]|=U(1)<<i;}
 for(int i=0;i<n;i++)if(popcount(m[i])!=3)abort();
}
int main(){
 while(cin>>G){
  if(G==">>graph6<<")continue;
  parse();numGraphs++;
  for(int i=0;i<n;i++)base(U(1)<<i,i,i,1);
 }
 cout<<"graphs "<<numGraphs<<" n "<<n;
 for(int i=1;i<=4;i++)cout<<"  k"<<i<<" "<<totalTrees[i];
 cout<<" zero contraction-four-flow failures\n";
}
