#define ORDERED_AUDIT
#include "exact-ordered.cpp"
string dec(Wide t){if(!t)return "0";string a;for(;t;t/=10)a+=(char)('0'+t%10);reverse(a.begin(),a.end());return a;}
int main(){
 setup();ifstream in("major5");int n,m;in>>n>>m;vsz.resize(n);
 for(int i=0;i<n;i++){int k;in>>k;V D(k);for(int &x:D)in>>x;vsz[i]=k-3;localinit(D);}
 for(int k;cin>>k;){
  vector<int>A(k);int s=0;for(int &i:A)cin>>i,s+=vsz[i];
  Poly p={{0,1}};for(int i:A)p=mul(p,factors[i]);
  cout<<dec(eval(p,s));
  for(int i=0;i<k;i++){
   int t=A[i];Poly q=divide(p,factors[t]);
   for(auto &e:events[t])cout<<" "<<i<<","<<i<<","<<e.x<<","<<e.y<<":"<<dec(eval2(q,e.f,s));
   for(int j=i+1;j<k;j++){
    int u=A[j];auto r=divide(q,factors[u]);
    for(auto &e:getCross(t,u))cout<<" "<<i<<","<<j<<","<<e.x<<","<<e.y<<":"<<dec(eval2(r,e.f,s));
   }
  }
  cout<<"\n";
 }
}
