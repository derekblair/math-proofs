#include <cstdint>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using H=array<int,3>; using K=array<H,3>;
int mod(int z){return (z%3+3)%3;}
int main(int argc,char**argv){
 assert(argc==4);
 const string dir=argv[1],oldkeys=argv[2],oldsel=argv[3];
 const array<string,4> width{"10x10","10x9","10x8","9x9"};
 array<vector<K>,4> keys;array<set<K>,4> proven;
 auto read=[](string path){ifstream f(path);assert(f);vector<K> z;K x{};while(f>>x[0][0]){for(int i=1;i<9;i++)assert(f>>x[i/3][i%3]);z.push_back(x);}return z;};
 for(int k=0;k<4;k++){keys[k]=read(dir+"/KEYS26-no11-"+width[k]+".txt");assert(keys[k].size()==84);}
 auto older=read(oldkeys);ifstream os(oldsel);assert(os);int z;while(os>>z){assert(0<=z&&z<int(older.size()));proven[0].insert(older[z]);}
 assert(proven[0].size()==17);
 ifstream choices(dir+"/SELECT26-no11.txt");assert(choices);string w;int k,reuse;long long cnt;
 int chosen=0;
 while(choices>>w>>k>>cnt>>reuse){auto it=find(width.begin(),width.end(),w);assert(it!=width.end()&&k>=0&&k<84&&cnt>=0);int g=it-width.begin();assert(proven[g].insert(keys[g][k]).second);chosen++;}
 assert(chosen==39);
 const H L{6,10,10},A{8,9,9},P{9,7,10},N{9,10,7},D{10,8,8};
 const array<H,5> T{L,A,P,N,D};const int neg[5]={0,1,3,2,4};
 const int grp[5]={0,3,1,1,2},holes[5]={0,0,1,2,2};
 // Use just the canonical orientation for P. N is handled through sign or reversal.
 array<array<array<H,5>,5>,5> Def{};
 for(int k=0;k<5;k++)if(k!=3)for(int a=0;a<5;a++)for(int b=0;b<5;b++){
  int h=holes[k];int n=T[k][mod(h+2)]-T[k][mod(h+1)];bool one=false;
  for(int i=-8;i<=8;i++)for(int j=-8;j<=8;j++){
   H z{i,j,n-i-j};bool ok=true;
   for(int v=0;v<3;v++)ok &= z[(v+2)%3]-z[v]==T[a][mod(v-h)]-T[b][v];
   if(ok){assert(!one);one=true;Def[k][a][b]=min(z,min(H{z[1],z[2],z[0]},H{z[2],z[0],z[1]}));}
  }assert(one);
 }
 // Precompute exact support for all ordered three-projection input labels, not just orbits.
 vector<vector<unsigned char>> lookup(5,vector<unsigned char>(15625));
 for(int k=0;k<5;k++)if(k!=3)for(int raw=0;raw<15625;raw++){
  int d=raw;K key{};
  for(int i=0;i<3;i++){int a=d%5;d/=5;int b=d%5;d/=5;key[i]=Def[k][a][b];}
  sort(key.begin(),key.end());lookup[k][raw]=proven[grp[k]].count(key);
 }
 uint64_t covered=0,uncovered=0;array<uint64_t,4> by{};
 for(int raw=0;raw<9765625;raw++){
  int a=raw,M[5][5]{};
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){M[i][j]=a%5;M[j][i]=neg[a%5];a/=5;}
  bool hit=false;
  for(int e=0;e<5&&!hit;e++)for(int s=0;s<5&&!hit;s++)if(e!=s)for(int sign=0;sign<2&&!hit;sign++){
   int k=sign?neg[M[e][s]]:M[e][s];if(k==3)continue;
   int code=0,j=1;
   for(int v=0;v<5;v++)if(v!=e&&v!=s){
    int a=M[s][v],b=M[e][v];if(sign){a=neg[a];b=neg[b];}
    code+=(a+5*b)*j;j*=25;
   }
   if(lookup[k][code]){hit=true;by[grp[k]]++;}
  }
  if(hit)covered++;else uncovered++;
 }
 for(int i=0;i<4;i++)cout<<width[i]<<" first-assigned "<<by[i]<<"\n";
 cout<<"prior keys 17 selected extra "<<chosen<<" all raw "<<covered+uncovered<<" covered "<<covered<<" uncovered "<<uncovered<<"\n";
 assert(covered==9765625&&uncovered==0);
}
