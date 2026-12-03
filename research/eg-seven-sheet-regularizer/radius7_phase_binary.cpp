#include <algorithm>
#include "symmetry_cuts.hpp"
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
#ifndef EG_LAST_GAIN
#define EG_LAST_GAIN 3
#endif
constexpr int S=7,V=238,N=34;
const int L[6]={1,1,2,2,1,29}, Z[6]={0,0,0,1,1,EG_LAST_GAIN};
struct E{int v,w,j;};
struct Pair{int a,b;vector<int> shifts;};
struct Edge{int a,b,g,j;};
struct Graph{
 array<vector<E>,V> A;
 array<bool,V> used{};
 array<array<int,36>,6> P{};
 int u0,v0,target,K,radius;unsigned phases;array<int,7> length;
 Graph(){
  int next=4,j=0;
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
   P[j][0]=a;
   for(int k=1;k<L[j];k++)P[j][k]=next++;
   P[j][L[j]]=b;
  }
  assert(next==N);
 }
 void add(int a,int b,int g,int w,int j,bool in){
  for(int x=0;x<S;x++){
   int u=S*a+x,v=S*b+(x+g)%S;
   if(in){A[u].push_back({v,w,j});A[v].push_back({u,w,j});}
   else{
    assert(A[u].back().v==v&&A[u].back().j==j&&A[v].back().v==u&&A[v].back().j==j);
    A[u].pop_back();A[v].pop_back();
   }
  }
 }
 void immutable(int a,int b,int c,int d){
  for(auto &v:A)v.clear();
  for(int j=0;j<6;j++){
   int u=P[j][0],prev=0;
   for(int k=1;k<=L[j];k++){
    int v=P[j][k];
    if(k!=L[j]&&v!=a&&v!=b&&v!=c&&v!=d)continue;
    add(u,v,k==L[j]?Z[j]:0,k-prev,j*36+k,true);
    u=v;prev=k;
   }
  }
 }
 int go(int u,int len,unsigned first,unsigned second){
  for(auto e:A[u]){
   if(u==u0&&e.j==target)continue;
   unsigned a=first,b=second;
 int s=u/7<e.v/7?u%7:e.v%7;
 if(e.j==250)a|=1u<<s;
 if(e.j==251)b|=1u<<s;
 if (popcount(a)>1 || popcount(b)>1) continue;
   int w=len+e.w;
   if(w>=K)continue;
   if(e.v==v0){
    int q=w+1;
    if(b&&q>=4&&!(q&(q-1))){ assert(a==1); unsigned z=countr_zero(b); phases|=b;length[z]=q;if(popcount(phases)>=2)return q;}
   } else if(!used[e.v]){
    used[e.v]=true;
    int q=go(e.v,w,a,b);
    used[e.v]=false;
    if(q)return q;
   }
  }
  return 0;
 }
 int test(Edge e, Edge f,int k){
  K=k;target=250;phases=0;length.fill(0);
  u0=S*e.a;v0=S*e.b+e.g;
  add(e.a,e.b,e.g,1,250,true);add(f.a,f.b,f.g,1,251,true);
  used[u0]=true;int q=go(u0,0,1u,0);used[u0]=false;
  add(f.a,f.b,f.g,1,251,false);add(e.a,e.b,e.g,1,250,false);
  return popcount(phases)>=2;
 }
};
int main(int argc,char**argv){
 int limit=32;
 vector<Pair>C;int a,b,g;
 while(cin>>a>>b>>g){
  if(C.empty()||C.back().a!=a||C.back().b!=b)C.push_back({a,b,{}});
  C.back().shifts.push_back(g);
 }
 Graph G;long long work=0,negative=0;
 for(int i=0;i<int(C.size());i++)for(int j=i+1;j<int(C.size());j++){
  auto &p=C[i],&q=C[j];
  if(p.a==q.a||p.a==q.b||p.b==q.a||p.b==q.b)continue;
  G.immutable(p.a,p.b,q.a,q.b);
  for(int x:p.shifts)for(int y:q.shifts){
   work++;
   int v=G.test({p.a,p.b,x,0},{q.a,q.b,y,0},limit);
   if(v){negative++;cout<<p.a<<" "<<p.b<<" "<<x<<" "<<q.a<<" "<<q.b<<" "<<y;for(int z=0;z<7;z++)if(G.length[z])cout<<" "<<z<<" "<<G.length[z];cout<<"\n";}
  }
 }
 cerr<<"tested "<<work<<" mutually compatible orbit pairs, forbade "<<negative<<"\n";
}
