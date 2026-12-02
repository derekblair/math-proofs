#define ORDERED_AUDIT
#include "exact-ordered.cpp"
int main(){
 ifstream in("major5");int n,m;in>>n>>m;vector<V>T(n);
 for(int i=0;i<n;i++){int k;in>>k;T[i].resize(k);for(int &x:T[i])in>>x;}
 for(int k;cin>>k;){
  uint64_t D[64]={0,1,3},U[64]={6,4,0};int N=3;
  for(int j=0;j<k;j++){
   int i;cin>>i;auto &t=T[i];auto lift=[&](uint64_t x){return (x&7)|((x&~7)<<(N-3));};
   uint64_t u[6]={};
   for(int a=0;a<(int)t.size();a++)for(int b=0;b<(int)t.size();b++)if(t[a]>>b&1)u[b]|=1ull<<a;
   for(int a=0;a<3;a++)D[a]|=lift(t[a]),U[a]|=lift(u[a]);
   for(int a=3;a<(int)t.size();a++)D[N+a-3]=lift(t[a]),U[N+a-3]=lift(u[a]);
   N+=t.size()-3;
  }
  cout<<quick(D,U,N)<<"\n";
 }
}
