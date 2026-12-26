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
 assert(argc==2);
 const string dir=argv[1];
 const array<string,5> width{"10x10","10x9","10x8","9x9","9x8"};
 array<vector<K>,5> keys;array<set<K>,5> proven;
 auto read=[](string path){ifstream f(path);assert(f);vector<K> z;K x{};while(f>>x[0][0]){for(int i=1;i<9;i++)assert(f>>x[i/3][i%3]);z.push_back(x);}return z;};
 const int sizes[5]={286,220,220,286,220};
 for(int k=0;k<5;k++){keys[k]=read(dir+"/KEYS25-no11-"+width[k]+".txt");assert(keys[k].size()==size_t(sizes[k]));}
 ifstream choices(dir+"/SELECT25-no11.txt");assert(choices);string w,st;int k;long long cnt,rawCoverage;
 int chosen=0;
 while(choices>>w>>k>>cnt>>st>>rawCoverage){auto it=find(width.begin(),width.end(),w);assert(it!=width.end()&&cnt>=0);int g=it-width.begin();assert(k>=0&&k<sizes[g]&&proven[g].insert(keys[g][k]).second);chosen++;}
 assert(chosen==127);
 const array<H,7> T{{{5,10,10},{7,9,9},{8,7,10},{8,10,7},{9,8,8},{10,6,9},{10,9,6}}};
 const int neg[7]={0,1,3,2,4,6,5};
 const int grp[7]={0,3,2,-1,4,-1,1},holes[7]={0,0,1,-1,2,-1,2};
 // Use just the canonical orientation for P. N is handled through sign or reversal.
 array<array<array<H,7>,7>,7> Def{};
 for(int k=0;k<7;k++)if(grp[k]>=0)for(int a=0;a<7;a++)for(int b=0;b<7;b++){
  int h=holes[k];int n=T[k][mod(h+2)]-T[k][mod(h+1)];bool one=false;
  for(int i=-8;i<=8;i++)for(int j=-8;j<=8;j++){
   H z{i,j,n-i-j};bool ok=true;
   for(int v=0;v<3;v++)ok &= z[(v+2)%3]-z[v]==T[a][mod(v-h)]-T[b][v];
   if(ok){assert(!one);one=true;Def[k][a][b]=min(z,min(H{z[1],z[2],z[0]},H{z[2],z[0],z[1]}));}
  }assert(one);
 }
 // Precompute exact support for all ordered three-projection input labels, not just orbits.
 vector<vector<unsigned char>> lookup(7,vector<unsigned char>(117649));
 for(int k=0;k<7;k++)if(grp[k]>=0)for(int raw=0;raw<117649;raw++){
  int d=raw;K key{};
  for(int i=0;i<3;i++){int a=d%7;d/=7;int b=d%7;d/=7;key[i]=Def[k][a][b];}
  sort(key.begin(),key.end());lookup[k][raw]=proven[grp[k]].count(key);
 }
 uint64_t covered=0,uncovered=0;array<uint64_t,5> by{};
 for(int raw=0;raw<282475249;raw++){
  int a=raw,M[5][5]{};
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){M[i][j]=a%7;M[j][i]=neg[a%7];a/=7;}
  bool hit=false;
  for(int e=0;e<5&&!hit;e++)for(int s=0;s<5&&!hit;s++)if(e!=s)for(int sign=0;sign<2&&!hit;sign++){
   int k=sign?neg[M[e][s]]:M[e][s];if(grp[k]<0)continue;
   int code=0,j=1;
   for(int v=0;v<5;v++)if(v!=e&&v!=s){
    int a=M[s][v],b=M[e][v];if(sign){a=neg[a];b=neg[b];}
    code+=(a+7*b)*j;j*=49;
   }
   if(lookup[k][code]){hit=true;by[grp[k]]++;}
  }
  if(hit)covered++;else uncovered++;
 }
 for(int i=0;i<5;i++)cout<<width[i]<<" first-assigned "<<by[i]<<"\n";
 cout<<"selected keys "<<chosen<<" all raw "<<covered+uncovered<<" covered "<<covered<<" uncovered "<<uncovered<<"\n";
 assert(covered==282475249&&uncovered==0);
}
