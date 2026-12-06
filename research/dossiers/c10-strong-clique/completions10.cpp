#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,20>;
using U=__uint128_t;
using E=pair<int,int>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void add(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
bool path(const G&A,int n,int x,int y,int d){
 auto walk=[&](auto&&self,int v,unsigned R,int l)->bool{
  if(l==1)return A[v]>>y&1;
  for(unsigned q=A[v]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),l-1))return true;
  return false;
 };
 return walk(walk,x,((1u<<n)-1)^((1u<<x)|(1u<<y)),d);
}
bool covered(const G&A,int i,int j,int n){
 for(int r=0;r<n;r+=2){
  unsigned mask=3u<<r;
  if((mask&((1u<<i)|(1u<<j)))||((A[i]|A[j])&mask))continue;
  return false;
 }
 return true;
}
U key(const G&A,int m){
 const int n=2*m;
 vector<int> colors(n);
 for(int i=0;i<n;i++)colors[i]=pc(A[i])*21+pc(A[i^1]);
 for(int k=0;k<n;k++){
  vector<vector<int>> S(n);
  for(int i=0;i<n;i++){
   for(unsigned q=A[i]^(1u<<(i^1));q;q&=q-1)S[i].push_back(colors[lo(q)]);
   sort(S[i].begin(),S[i].end());
   S[i].insert(S[i].begin(),{colors[i],colors[i^1]});
  }
  auto T=S;sort(T.begin(),T.end());T.erase(unique(T.begin(),T.end()),T.end());
  vector<int>D(n);
  for(int i=0;i<n;i++)D[i]=lower_bound(T.begin(),T.end(),S[i])-T.begin();
  if(D==colors)break;
  colors.swap(D);
 }
 map<pair<int,int>,vector<int>> M;
 for(int i=0;i<m;i++)M[minmax(colors[2*i],colors[2*i+1])].push_back(i);
 vector<vector<int>> Q;for(auto&[c,v]:M)Q.push_back(v);
 int P[16]{};
 U best=~U(0);
 auto solve=[&](auto&&self,int z,int used)->void{
  if(z==int(Q.size())){
   U out=0;int b=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,b++)if(A[P[i]]>>P[j]&1)out|=U(1)<<b;
   best=min(best,out);return;
  }
  auto p=Q[z];
  do{
   auto orient=[&](auto&&it,int s)->void{
    if(s==int(p.size())){self(self,z+1,used+s);return;}
    int x=2*p[s],y=x+1;
    if(colors[x]>colors[y])swap(x,y);
    P[2*(used+s)]=x;P[2*(used+s)+1]=y;it(it,s+1);
    if(colors[x]==colors[y]){P[2*(used+s)]=y;P[2*(used+s)+1]=x;it(it,s+1);}
   };
   orient(orient,0);
  }while(next_permutation(p.begin(),p.end()));
 };
 solve(solve,0,0);
 return best;
}
int main(int argc,char**argv){
 int target=atoi(argv[1]),n=2*target,cap=argc>2?atoi(argv[2]):100;
 int m;vector<G> starts;
 while(cin>>m){
  G G0{};for(int j=0;j<2*m;j++)cin>>G0[j];
  if(m==target)starts.push_back(G0);
 }
 set<U> seen;
 long all=0;vector<long> per;
 for(auto&A:starts){
  vector<E> can;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)
   if(pc(A[x])<cap&&pc(A[y])<cap&&!(A[x]>>y&1)&&!path(A,n,x,y,9))can.push_back({x,y});
  long total=0;int typmax=0;long typ=0;
  auto go=[&](auto&&self,G B,int from)->void{
   total++;
   if(seen.insert(key(B,target)).second){
   vector<unsigned> types;unsigned cannot[20]{};
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(path(B,n,i,j,8))cannot[i]|=1u<<j,cannot[j]|=1u<<i;
   int potentialIn=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((B[i]>>j&1)&&covered(B,i,j,n))potentialIn++;
   cout<<"A "<<potentialIn;for(int i=0;i<n;i++)cout<<" "<<B[i];cout<<";";
   for(unsigned M=1;M<(1u<<n);M++){
    bool ok=true;for(unsigned s=M;s;s&=s-1)if(cannot[lo(s)]&M){ok=false;break;}
    if(!ok)continue;
    G C=B;for(unsigned s=M;s;s&=s-1)add(C,n,lo(s));unsigned H=0;
    for(unsigned s=M;s;s&=s-1)if(covered(C,lo(s),n,n))H|=s&-s;
    if(H){types.push_back(M);cout<<" "<<M<<":"<<H;}
   }
   cout<<'\n';typ+=types.size();typmax=max(typmax,int(types.size()));
   }
   for(int k=from;k<int(can.size());k++){
    auto[x,y]=can[k];if(pc(B[x])>=cap||pc(B[y])>=cap||path(B,n,x,y,9))continue;
    G C=B;add(C,x,y);self(self,C,k+1);
   }
  };
  go(go,A,0);
  cerr<<"missing legal "<<can.size()<<" completions "<<total<<" total types "<<typ<<" max types "<<typmax<<'\n';
  all+=total;per.push_back(total);
 }
 cerr<<"total "<<all<<" unique "<<seen.size()<<'\n';
}
