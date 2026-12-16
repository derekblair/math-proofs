#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <cstdint>
#include <fstream>
#include <cassert>
using namespace std;
using W=array<uint8_t,9>;
using P=array<int,9>;
int plusg[9][9],minusg[9][9],negate_g[9];
struct R{W word;P m;int key;};
bool auto_ok(W const&w){
 int hit=0;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(w[i]==w[j]){
  int d=minusg[i][j];int h=(1<<d)|(1<<negate_g[d]);
  if(hit&h)return false;
  hit|=h;
 }
 return true;
}
bool can(W const&a,W const&b){
 int hit=0;
 for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(a[i]==b[j]){
  int h=1<<minusg[i][j];if(hit&h)return false;hit|=h;
 }
 return true;
}
int main(int argc,char**argv){
 bool cyc=argc>1&&string(argv[1])=="cyclic";
 for(int i=0;i<9;i++)for(int j=0;j<9;j++){
  plusg[i][j]=cyc?(i+j)%9:3*((i/3+j/3)%3)+(i%3+j%3)%3;
  minusg[i][j]=cyc?(i+9-j)%9:3*((i/3+3-j/3)%3)+(i%3+3-j%3)%3;
 }
 for(int i=0;i<9;i++)negate_g[i]=minusg[0][i];
 W perm={0,1,2,3,4,5,6,7,8};vector<R> V;
 unordered_map<int,vector<int>> buckets;
 do{
  W g;P cnt={};int key=0;
  for(int i=0;i<9;i++) {g[i]=minusg[perm[i]][i];cnt[g[i]]++;}
  if(!auto_ok(g))continue;
  bool minRep=true;
  for(int t=1;t<9;t++){
    W tr;for(int i=0;i<9;i++)tr[i]=g[plusg[i][t]];
    if(tr<g){minRep=false;break;}
  }
  if(!minRep)continue;
  for(int i=0;i<9;i++){assert(cnt[i]<=3);key|=cnt[i]<<(2*i);}
  buckets[key].push_back(V.size());V.push_back({g,cnt,key});
 }while(next_permutation(perm.begin(),perm.end()));
 cerr<<"orbits "<<V.size()<<" buckets "<<buckets.size()<<endl;
 ofstream out(cyc?"CYCLIC-ORBITS-TRIPLES.txt":"F3-ORBITS-TRIPLES.txt");
 uint64_t p=0,T=0,N=0;
 for(int a=0;a<(int)V.size();a++)for(int b=a+1;b<(int)V.size();b++){
  int key=0,dot=0;bool ok=true;
  for(int i=0;i<9;i++){int c=3-V[a].m[i]-V[b].m[i];
   if(c<0){ok=false;break;}key|=c<<(2*i);
   dot+=V[a].m[i]*V[b].m[i];
  }
  if(!ok||dot>9)continue;
  auto j=buckets.find(key);if(j==buckets.end()||j->second.back()<=b)continue;
  if(!can(V[a].word,V[b].word))continue;
  ++p;
  for(auto c_it=upper_bound(j->second.begin(),j->second.end(),b);c_it!=j->second.end();++c_it){
   int c=*c_it;
   if(!can(V[a].word,V[c].word)||!can(V[b].word,V[c].word))continue;
   ++T;
   bool split=true;
   for(int y:V[a].m)if(y!=1)split=false;
   for(int y:V[b].m)if(y!=1)split=false;
   for(int y:V[c].m)if(y!=1)split=false;
   if(split)continue;
   ++N;
   for(int x:{a,b,c})for(auto y:V[x].word)out<<int(y)<<' ';
   out<<'\n';
  }
 }
 cerr<<"extensions "<<p<<" triples "<<T<<" not 3 distinct orbit cliques "<<N<<endl;
}
