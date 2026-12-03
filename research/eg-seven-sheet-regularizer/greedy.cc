#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <utility>
#include <vector>
using namespace std;

constexpr int PRIME=7, N=34, TOTAL=N*PRIME;
const int lens[6]={1,1,2,2,1,29}, volt[6]={0,0,0,1,1,3};
struct Graph {
 array<vector<int>,TOTAL> edge;
 void join(int a,int b){edge[a].push_back(b);edge[b].push_back(a);}
 void unlink(int a,int b){assert(edge[a].back()==b && edge[b].back()==a);edge[a].pop_back();edge[b].pop_back();}
 bool adjacent(int a,int b){return find(edge[a].begin(),edge[a].end(),b)!=edge[a].end();}
 void match(int a,int b,int g,bool up){
  for(int k=0;k<PRIME;k++){
   int u=PRIME*a+k,v=PRIME*b+(k+g)%PRIME;
   if(up)join(u,v); else unlink(u,v);
  }
 }
 Graph(){
  int j=0,next=4;
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,j++){
   vector<int> p{a};
   for(int x=1;x<lens[j];x++)p.push_back(next++);
   p.push_back(b);
   for(int z=0;z<lens[j];z++)for(int k=0;k<PRIME;k++)
    join(PRIME*p[z]+k,PRIME*p[z+1]+(k+(z+1==lens[j]?volt[j]:0))%PRIME);
  }
  assert(next==N);
 }
 int steps=0,cap=0,maxLen=0,target=-1,base=-1;
 array<bool,TOTAL> used{};
 bool forbid(int u,int depth) {
  if(++steps>cap) return true; // treat unknown as forbidden for the search
  if(depth==maxLen) return false;
  for(int v:edge[u]){
   if(u==base&&v==target)continue;
   if(v==target) {
    int len=depth+2;
    if(len>=4 && !(len&(len-1)))return true;
   }else if(!used[v]){
    used[v]=true;
    bool x=forbid(v,depth+1);
    used[v]=false;
    if(x)return true;
   }
  }
  return false;
 }
 bool allowed(int a,int b,int g,int limit,int budget) {
  int u=PRIME*a,v=PRIME*b+g;
  if(adjacent(u,v))return false;
  match(a,b,g,true);
  steps=0;cap=budget;maxLen=limit-1;target=v;base=u;
  used[u]=true;
  bool ok=!forbid(u,0);
  used[u]=false;
  if(!ok)match(a,b,g,false);
  return ok;
 }
};
int main(int argc,char**argv) {
 int seed=argc>1?atoi(argv[1]):1,tours=argc>2?atoi(argv[2]):50000;
 int maxLen=argc>3?atoi(argv[3]):16,budget=argc>4?atoi(argv[4]):300000;
 mt19937 rng(seed);
 int record=0;
 for(int it=0;it<tours;it++){
  Graph G;
  vector<int> open;
  for(int j=4;j<N;j++)open.push_back(j);
  vector<array<int,3>> match;
  while(open.size()){
   shuffle(open.begin(),open.end(),rng);
   const int a=open.back();
   vector<pair<int,int>> cand;
   for(int i=0;i<int(open.size())-1;i++)for(int g=0;g<PRIME;g++)
    cand.push_back({i,g});
   shuffle(cand.begin(),cand.end(),rng);
   bool ok=false;
   for(auto [i,g]:cand){
    int b=open[i];
    if(G.allowed(a,b,g,maxLen,budget)){
     match.push_back({a,b,g});open.pop_back();open.erase(open.begin()+i);
     ok=true;break;
    }
   }
   if(!ok)break;
  }
  if(int(match.size())>record){
   record=int(match.size());
   cout<<it<<" size "<<record<<": ";
   for(auto z:match)cout<<z[0]<<","<<z[1]<<","<<z[2]<<";";
   cout<<endl;
  }
  if(open.empty())break;
 }
}
