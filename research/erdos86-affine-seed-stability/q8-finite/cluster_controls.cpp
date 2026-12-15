#include <random>
#define main splice_driver
#include "splice_cluster_all.cpp"
#undef main
Adj project(const Adj& A,int t){
 Adj B;
 for(int x=0;x<128;++x)B[x]=A[x^t];return B;
}
int main(){
 int n,chosen;cin>>n;
 vector<Adj> rows;
 for(int i=0;i<n;++i){
  int k;cin>>k;
  for(int j=0;j<k;++j){
   cin>>chosen;Adj a;
   for(int x=0;x<128;x++)cin>>a[x];
   rows.push_back(a);
  }
 }
 assert(rows.size()==604);
 array<Word,7> low{};
 for(int i=0;i<7;++i)for(int x=0;x<128;++x)if(!(x>>i&1))low[i]|=Word(1)<<x;
 mt19937 g(826321);
 for(int q=0;q<1000;q++){
  int i=g()%604,j=g()%604,t=g()%128;
  Adj A=rows[i],B=rows[j];Masks X=masks(A),Y=masks(B);
  for(int b=0;b<7;b++)if(t>>b&1)for(int d=0;d<7;d++)if(d!=b){
   Word w=Y[d];Y[d]=((w&low[b])<<(1<<b))|((w&~low[b])>>(1<<b));
  }
  assert(Y==masks(project(B,t)));
  vector<int> ind;
  int e=matching(A,B,t,64,ind);assert(e<=64);
  for(int cutoff:{e-1,e,e+1,53})if(lower(X,Y,cutoff)) assert(e>cutoff);
  for(int x:ind)for(int y:ind)if(popcount(U(x^y))==1){
   int d=countr_zero(U(x^y));
   assert(!(((A[x]&B[x^t])>>d)&1));
  }
 }
 cout<<"verified 1000 bit-shift, lower-bound, and independent-set controls"<<endl;
}
