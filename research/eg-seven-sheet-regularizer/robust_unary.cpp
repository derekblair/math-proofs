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
vector<int>A[V];
bool used[V];
vector<int> Q;
int u0,v0,radius; int low,high,gain;
bool go(int u,int k,unsigned mask) {
 for(int v:A[u]){
 int a=u/7,b=v/7; unsigned t=mask;
 if(a==low&&b==high&&(v-u+238)%7==gain)t|=1u<<(u%7);
 if(a==high&&b==low&&(u-v+238)%7==gain)t|=1u<<(v%7);
  if(v==v0){
   int n=Q.size()+1;
   if(u!=u0&&n>=4&&n<=k&&!(n&(n-1))&&survives(t|1u,0,radius)){
    Q.push_back(v);
    return true;
   }
  }else if(int(Q.size())<k&&!used[v]){
    used[v]=true;Q.push_back(v);
    bool yes=go(v,k,t);
    used[v]=false;
    if(yes)return true;
    Q.pop_back();
  }
 }
 return false;
}
void add(int a,int b,int g,bool insert){
 for(int x=0;x<S;x++){
  int u=S*a+x,v=S*b+(x+g)%S;
  if(insert){A[u].push_back(v);A[v].push_back(u);}
  else{
   assert(A[u].back()==v&&A[v].back()==u);A[u].pop_back();A[v].pop_back();
  }
 }
}
int main(int argc,char**argv){
 int lim=32; radius=argc>1?atoi(argv[1]):2;
 int next=4,j=0,n=0,cut=0;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
  int u=a;
  for(int i=1;i<L[j];i++){add(u,next,0,true);u=next++;}
  add(u,b,Z[j],true);
 }
 assert(next==N);
 for(int a=4;a<N;a++)for(int b=a+1;b<N;b++)for(int g=0;g<S;g++){
  low=a;high=b;gain=g;u0=S*a;v0=S*b+g;
  if(find(A[u0].begin(),A[u0].end(),v0)!=A[u0].end())continue;
  n++;add(a,b,g,true);
  Q={u0};used[u0]=true;
  if(go(u0,lim,1u)){
   cut++;
   cout<<"["<<Q.size()<<",[["<<a<<","<<b<<","<<g<<"]],[";
   for(int i=0;i<int(Q.size());i++)cout<<(i?",":"")<<Q[i];
   cout<<"]]\n";
  }
  used[u0]=false;add(a,b,g,false);
 }
 cerr<<"candidate orbits "<<n<<"; exact exclusions "<<cut<<"\n";
}
