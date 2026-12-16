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
U m[62],all_;int n,L,gi,cl[62],Ssize[16],parent[62],cutCount;string G;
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
array<U,4> dp(int a,int p,int k,U B,int gone=-1){
 if(B>>a&1)return {0,leafstate(a,1,k),leafstate(a,2,k),leafstate(a,3,k)};
 U r=m[a]&~(U(1)<<p);
 if(gone>=0)r&=~(U(1)<<gone);
 int b=countr_zero(r);r&=r-1;
 if(!r)return dp(b,a,k,B,gone);
 int c=countr_zero(r); if(r&(r-1))abort();
 auto x=dp(b,a,k,B,gone),y=dp(c,a,k,B,gone);
 return {0,conv(x[2],y[3])|conv(x[3],y[2]),conv(x[1],y[3])|conv(x[3],y[1]),conv(x[1],y[2])|conv(x[2],y[1])};
}
bool nz4(U B,int k,int gone=-1){
 U Q=B; if(gone>=0)Q&=~(U(1)<<gone);
 int a=countr_zero(Q);int b=countr_zero(m[a]&~B);
 return dp(b,a,k,B,gone)[1]&leafstate(a,1,k);
}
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
 U positive=0; for(U Q=B; Q; Q&=Q-1){int b=countr_zero(Q);if(nz4(B,k,b))positive|=U(1)<<b;}
 cout<<"leaf deletions with 4-flow "<<hex<<positive<<dec<<"\n"<<flush;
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
void parse(){
 n=G[0]-63; if(n<4||n>=62)abort();
 L=n/2+1;all_=(U(1)<<n)-1;
 for(int i=0;i<n;i++)m[i]=0;
 for(int j=1,z=0;j<n;j++)for(int i=0;i<j;i++,z++)
  if((G[1+z/6]-63)>>(5-z%6)&1){m[i]|=U(1)<<j;m[j]|=U(1)<<i;}
 for(int i=0;i<n;i++)if(popcount(m[i])!=3)abort();
}
int main(){
 while(cin>>G){
  if(G==">>graph6<<")continue;
  parse();numGraphs++;
  for(int i=0;i<n;i++)rec(U(1)<<i,m[i],(U(1)<<i)-1,1);
 }
 cout<<"graphs "<<numGraphs<<" n "<<n;
 for(int i=1;i<=4;i++)cout<<"  k"<<i<<" "<<totalTrees[i];
 cout<<" zero contraction-four-flow failures\n";
}
