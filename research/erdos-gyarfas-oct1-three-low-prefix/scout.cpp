#include<bits/stdc++.h>
using namespace std;
using LL=unsigned long long;
constexpr int b=256;
using BS=bitset<b+1>;
vector<pair<int,int>> edge;
vector<pair<int,int>> cube_edges={{0,1},{0,2},{0,4},{1,3},{1,5},{2,3},{2,6},{3,7},{4,5},{4,6},{5,7},{6,7}};
const int n=11;
vector<array<int,2>> g[n]; int wt[15], roots[3]={8,9,10};
vector<vector<vector<int>>> paths[3];vector<vector<int>> ccyc;
struct Record { vector<int> e; int mask;};
vector<Record>P[3],C;
void expath(int v,int dest,int mask,vector<int>&p,vector<Record>& rec){
  if(v==dest){rec.push_back({p,mask});return;}
  for(auto [u,j]:g[v]) if(!(mask>>u&1)){p.push_back(j);expath(u,dest,mask|(1<<u),p,rec);p.pop_back();}
}
void excyc(int u,int v,int mask,vector<int>&p){
 for(auto [w,j]:g[v]) {
  if(w==u&&p.size()>=2&&j>p[0]){p.push_back(j); C.push_back({p,mask});p.pop_back();}
  if(w>u&&!(mask>>w&1)){p.push_back(j);excyc(u,w,mask|(1<<w),p);p.pop_back();}
 }
}
BS DD;
bool hit(BS x,int k=0){return ((x<<k)&DD).any();}
bool hit2(const BS& x,const BS &y,int off){
  for(int i=0;i<=b;++i)if(x[i]&&hit(y,i+off))return true;
  return false;
}
int main(int argc,char**argv){
 mt19937 rng(617744009); int nrun=argc>1?atoi(argv[1]):1000000;
 for(int p=4;p<=b;p*=2)DD.set(p);
 int choice[3]={0,5,8}; // pairwise disjoint cube edges
 for(int i=0;i<12;++i){int k=0;while(k<3&&choice[k]!=i)++k;if(k==3)edge.push_back(cube_edges[i]);}
 for(int k=0;k<3;++k){auto [u,v]=cube_edges[choice[k]];edge.push_back({8+k,u});edge.push_back({8+k,v});}
 for(int j=0;j<edge.size();++j){auto[u,v]=edge[j];g[u].push_back({v,j});g[v].push_back({u,j});}
 vector<int>p;
 for(int i=0;i<3;++i){expath(8+(i+1)%3,8+(i+2)%3,1<<(8+(i+1)%3),p,P[i]);}
 for(int i=0;i<n;++i)excyc(i,i,1<<i,p);
 cerr<<"counts "<<P[0].size()<<" "<<P[1].size()<<" "<<P[2].size()<<" "<<C.size()<<"\n";
 long st[7]{};
 for(int rep=0;rep<nrun;++rep){
  for(int i=0;i<9;++i)wt[i]=6*(1+rng()%4);
  for(int j=0;j<3;++j) {
   int k=3*(1+rng()%3);
   int a=1+rng()%(k-1);
   wt[9+2*j]=2*a;wt[10+2*j]=2*(k-a);
  }
  BS G[3],A[3],U[3]; BS E,T,O;
  for(int i=0;i<3;++i)for(auto &r:P[i]){
    int x=0;for(int j:r.e)x+=wt[j]; if(x>b) continue;
    (r.mask>>(8+i)&1?G[i]:A[i]).set(x);
    U[i].set(x);
  }
  bool f=1;for(int i=0;i<3;++i)f&=hit(A[i])&&hit(A[i],2)&&hit(G[i]);if(!f)continue;st[0]++;
  T=A[0]; O=G[0]>>1;
  for(auto&r:C)if(r.mask>>8&1){int x=-2;for(int j:r.e)x+=wt[j];if(0<x&&x<=b)E.set(x);}
  if(!hit(E))continue;st[1]++;
  BS S=E|O,Q=T|O;
  if(!hit2(S,S,1)||!hit2(Q,Q,1))continue;st[2]++;
  if(!hit2(S,Q,0)||!hit2(S,Q,1)||!hit2(S,Q,2))continue;st[3]++;
  for(int i=0;i<3;++i)for(int j=i;j<3;++j)f&=hit2(U[i],U[j],0);
  if(!f)continue;st[4]++;
  cout<<rep<<"\n";for(int i=0;i<edge.size();++i)cout<<edge[i].first<<" "<<edge[i].second<<" "<<wt[i]<<"\n";
  for(int i=0;i<3;++i){for(int j=0;j<=b;++j)if(A[i][j])cerr<<j<<",";cerr<<" through ";for(int j=0;j<=b;++j)if(G[i][j])cerr<<j<<",";cerr<<"\n";}
  for(auto z:st)cerr<<z<<" ";cerr<<"\n";return 0;
 }
 for(auto z:st)cerr<<z<<" ";cerr<<"\n";return 1;
}
