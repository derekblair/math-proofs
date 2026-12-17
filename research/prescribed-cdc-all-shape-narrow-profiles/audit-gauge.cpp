#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);ifstream in(argv[1]);int k,n,rows=0,retained=0,wide=0,best=100;
 map<pair<int,int>,int> counts;
 while(in>>k>>n){
  array<vector<int>,3>P;bool mem[3][256]{};
  for(int j=0;j<n;j++){
   int c;in>>c;int p=(c>>5)&15,v=c&15;
   int a[3]={16*p+v,16*v+p,16*v+(p^v)};
   for(int g=0;g<3;g++){assert(!mem[g][a[g]]);P[g].push_back(a[g]);mem[g][a[g]]=true;}
  }
  if(k!=5)continue;
  int gap=-1;
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
   int overlap=0;for(int s=0;s<256;s++){
    int o=0;for(int q:P[i])o+=mem[j][q^s];overlap=max(o,overlap);
   }
   if(gap==-1)gap=n-overlap;else assert(gap==n-overlap);
  }
  counts[{n,gap}]++;rows++;
  if(4*n+2*gap<=256)retained++;
  if(n==64){++wide;best=min(best,gap);}
 }
 assert(rows==503&&retained==333&&wide==44&&best==2);
 cout<<"independent all three stem pair gauges, all 256 shifts: "<<rows<<" orbits, "<<retained<<" retained, "<<wide<<" width64 orbits minimum excess "<<best<<"\n";
}
