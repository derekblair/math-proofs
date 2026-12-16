#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=__uint128_t;
int tz(U a){return uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64));}
U m[126],all_;int n,L,cl[126],k; long long cnt[10], nodes=0;
template<class F> void each(U Z,F f){while(Z){int a=tz(Z);f(a);Z&=Z-1;}}
using Vec=vector<unsigned>;
using Four=array<Vec,4>;
unsigned label(int a,int p){return cl[a]==k-1?0:p<<(2*cl[a]);}
Vec conv(const Vec&A,const Vec&B,const Vec&C,const Vec&D){
 bool visited[4096]={};Vec Z;
 for(auto a:A)for(auto b:B)if(!visited[a^b]){visited[a^b]=true;Z.push_back(a^b);}
 for(auto a:C)for(auto b:D)if(!visited[a^b]){visited[a^b]=true;Z.push_back(a^b);}
 return Z;
}
Four solve(int a,int p,U B,int gone=-1){
 if(B>>a&1)return {Vec{},Vec{label(a,1)},Vec{label(a,2)},Vec{label(a,3)}};
 U r=m[a]&~(U(1)<<p); if(gone>=0)r&=~(U(1)<<gone);
 int b=tz(r);r&=r-1;
 if(!r)return solve(b,a,B,gone);
 int c=tz(r);if(r&(r-1))abort();
 auto X=solve(b,a,B,gone),Y=solve(c,a,B,gone);
 return {Vec{},conv(X[2],Y[3],X[3],Y[2]),conv(X[1],Y[3],X[3],Y[1]),conv(X[1],Y[2],X[2],Y[1])};
}
bool has4(U B,int gone=-1){
 U avail=B;if(gone>=0)avail&=~(U(1)<<gone);
 int a=tz(avail),b=tz(m[a]&~B);auto X=solve(b,a,B,gone);
 return find(X[1].begin(),X[1].end(),label(a,1))!=X[1].end();
}
bool visit(U A){
 U B=all_^A,R=B;k=0;
 while(R){
  U Z=0,Q=R&-R;
  while(Q){
   int a=tz(Q);U bit=U(1)<<a;Q^=bit;if(Z&bit)continue;
   Z|=bit;cl[a]=k;Q|=m[a]&B&~Z;
  }
  R&=~Z;k++;
 }
 if(k>7)abort();
 cnt[k]++;
 if(has4(B))return false;
 cout<<"WITNESS k="<<k<<" leaves groups:";
 each(B,[&](int a){cout<<" "<<a<<":"<<cl[a];});cout<<"\npos leaf deletes:";
 each(B,[&](int a){if(has4(B,a))cout<<" "<<a;});cout<<endl;
 return true;
}
bool rec(U A,U frontier,U forbidden,int s){
 nodes++;
 if(s==n-L)return visit(A);
 // An excluded vertex not yet dominated needs a future candidate neighbor.
 // A candidate neighbor can lie beyond the current frontier.
 U old=forbidden&~frontier;
 while(old){int v=tz(old);old&=old-1;if(!(m[v]&~forbidden))return false;}
 U P=frontier&~forbidden;
 while(P){
  int v=tz(P);U bit=U(1)<<v;P^=bit;U extra=m[v]&~A;
  if(!(extra&frontier)&&rec(A|bit,(frontier^bit)|extra,forbidden,s+1))return true;
  forbidden|=bit;
 }
 return false;
}
int main(){
 int mcnt,idx=0;
 while(cin>>n>>mcnt){
 L=n/2+1;all_=(U(1)<<n)-1;
 fill(m,m+126,0);fill(cnt,cnt+10,0);nodes=0;
 for(int e=0;e<mcnt;e++){int x,y;cin>>x>>y;m[x]|=U(1)<<y;m[y]|=U(1)<<x;}
 cout<<"graph "<<++idx<<" n "<<n<<endl;
 for(int i=0;i<n;i++)if(rec(U(1)<<i,m[i],(U(1)<<i)-1,1))return 0;
 cout<<"done nodes "<< nodes;for(int i=1;i<=7;i++)cout<<" "<<cnt[i];cout<<endl;
 }
}
