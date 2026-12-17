#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;
using U=unsigned;
struct Facet{int n,s,i,k; array<int,128> a;};
int I[128],D[128],M[128]; unsigned long long visit[128],tick;
bool visitLeft[128];
bool augment(int x){
 for(U a=I[x];a;a&=a-1){
  int y=x^(1<<countr_zero(a)); if(visit[y]==tick)continue;
  visit[y]=tick;
  if(M[y]<0||augment(M[y])){M[y]=x;D[x]=y;return true;}
 }
 return false;
}
int matching(const array<int,128>&a,const array<int,128>&b,int t,int cap,vector<int>& independent){
 fill(M,M+128,-1);fill(D,D+128,-1);
 int m=0;
 for(int x=0;x<128;x++)if(!(popcount(U(x))&1)){
   int mask=I[x]=a[x]&b[x^t];
   for(U e=mask;e;e&=e-1){
    int y=x^(1<<countr_zero(e));
    if(M[y]<0){M[y]=x;D[x]=y;if(++m>cap)return m;break;}
   }
 }
 for(int x=0;x<128;x++)if(!(popcount(U(x))&1)&&D[x]<0){
  ++tick;
  if(augment(x)&&++m>cap)return m;
 }
 if(m>cap)return m;
 fill(visitLeft,visitLeft+128,false); ++tick;
 queue<int> q;
 for(int x=0;x<128;x++)if(!(popcount(U(x))&1)&&D[x]<0){visitLeft[x]=true;q.push(x);}
 while(!q.empty()){
  int x=q.front();q.pop();
  for(U e=I[x];e;e&=e-1){
   int y=x^(1<<countr_zero(e));if(y==D[x]||visit[y]==tick)continue;
   visit[y]=tick;assert(M[y]>=0);
   if(!visitLeft[M[y]]){visitLeft[M[y]]=true;q.push(M[y]);}
  }
 }
 independent.clear();
 for(int x=0;x<128;x++)if((popcount(U(x))&1)?visit[x]!=tick:visitLeft[x])independent.push_back(x);
 assert(int(independent.size())==128-m);
 return m;
}
int main(int argc,char** argv){
 int n;cin>>n;vector<Facet> f(n);
 for(auto &h:f){cin>>h.n>>h.s>>h.i>>h.k;for(auto &a:h.a)cin>>a;}
 int first=argc>1?stoi(argv[1]):0,last=argc>2?stoi(argv[2]):n,lim=argc>3?stoi(argv[3]):n;
 vector<int> ind;int best=682;
 for(int j=first;j<min(last,n);j++){
  int results=0;
  array<int,7> p;iota(p.begin(),p.end(),0);
  do{
   array<int,128> perm,b;perm[0]=0;
   for(U x=1;x<128;x++)perm[x]=perm[x&(x-1)]|(1<<p[countr_zero(x)]);
   for(int x=0;x<128;x++)b[perm[x]]=perm[f[j].a[x]];
   for(int i=0;i<=j&&i<lim;i++){
    int cap=f[i].n+f[j].n+128-(best+1);
    for(int t=0;t<128;t++){
     int m=matching(f[i].a,b,t,cap,ind);
     if(m<=cap){
      best=f[i].n+f[j].n+128-m;cout<<"WITNESS "<<best<<" rows "<<i<<" "<<j<<" perm ";
      for(int v:p)cout<<v<<' ';cout<<" t "<<t<<" cross ";
      for(int v:ind)cout<<v<<' ';cout<<endl;++results;return 0;
     }
    }
   }
  }while(next_permutation(p.begin(),p.end()));
  cerr<<"completed transformed row "<<j<<" against "<<min(j+1,lim)<<" fixed rows, improvements "<<results<<endl;
 }
}
