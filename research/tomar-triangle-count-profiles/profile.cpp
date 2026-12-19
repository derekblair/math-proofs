#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**){
 string L;int rank=0;
 map<int,int> maskHist,threeAxes,fourAxes,jointCount;
 while(getline(cin,L)){
  auto p=L.find("\"rectangleCodes\":[");if(p==string::npos)return 2;
  const char* c=L.data()+p+18; array<int,3> m;
  for(int&i:m){char* d;i=strtol(c,&d,10);if(*d!=','&&*d!=']')return 3;c=d+1;}
  array<pair<int,int>,28> E;
  for(int i=0,k=0;i<8;i++)for(int j=i+1;j<8;j++)E[k++]={i,j};
  array<int,12>Z{},D{},adj;adj.fill(255);
  for(int r=0;r<3;r++)for(int i=0;i<4;i++){
   auto [u,v]=E.at((m[r]>>(5*i))&31);
   int a=4*r+i/2,b=4*r+2+i%2,k=4*r+i;
   Z[k]=(1<<u)|(1<<v);D[k]=(1<<a)|(1<<b);
   adj[a]&=~Z[k];adj[b]&=~Z[k];
  }
  vector<int> dom[3][5];array<int,3> masks{};
  for(int r=0;r<3;r++){
   array<int,8>I;for(int q=0,k=0;q<12;q++)if(q/4!=r)I[k++]=q;
   for(int a=0;a<256;a++){
    int z=0,d=0,ids=0;bool ok=true;
    for(int t=a;t;t&=t-1){int j=I[countr_zero((unsigned)t)];if((z&Z[j])||(d&D[j])){ok=false;break;}z|=Z[j];d|=D[j];ids|=1<<j;}
    if(!ok)continue;
    int depth=(4095^(15<<(4*r)))^d;
    auto match=[&](auto&& self,int t,int u)->bool{
     if(!t)return true;int best=255,j=-1;
     for(int p=t;p;p&=p-1){
      int i=countr_zero((unsigned)p),cand=adj[i]&u;
      if(!cand)return false;
      if(j<0||popcount((unsigned)cand)<popcount((unsigned)best)){j=i;best=cand;if(popcount((unsigned)cand)==1)break;}
     }
     for(;best;best&=best-1)if(self(self,t^(1<<j),u^(best&-best)))return true;
     return false;
    };
    if(match(match,depth,255^z)){int k=popcount((unsigned)a);dom[r][k].push_back(ids);masks[r]|=1<<k;}
   }
  }
  string word(125,'0');int total=0;
  for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<5;z++){
   if(x+y+z>11)continue;
   array<int,3> a={x,y,z};sort(a.begin(),a.end());
   if(a[2]==4&&a[0]>=2&&a[0]+a[1]>5)continue;
   bool ok=false;
   for(int i:dom[0][x]){if(ok)break;for(int j:dom[1][y]){
    if(popcount((unsigned)(i&j))>1)continue;
    for(int k:dom[2][z])if(popcount((unsigned)(i&k))<=1&&popcount((unsigned)(j&k))<=1){ok=true;break;}
    if(ok)break;
   }}
   total+=ok;word[25*x+5*y+z]+=ok;
  }
  if(argc>1)cout<<masks[0]<<' '<<masks[1]<<' '<<masks[2]<<' '<<word<<"\n";
  else if(rank==572)cout<<"rank572 "<<masks[0]<<' '<<masks[1]<<' '<<masks[2]<<' '<<total<<"\n";
  rank++;int a=0,b=0;
  for(int m:masks){maskHist[m]++;a+=bool(m&8);b+=bool(m&16);}
  threeAxes[a]++;fourAxes[b]++;jointCount[total]++;
 }
 if(argc>1)return 0;
 cout<<"total "<<rank<<" axis-3 "<<maskHist[15]<<" axis-4 "<<maskHist[23]<<"\n";
 auto print=[](auto i,auto m){cout<<i;for(auto [x,y]:m)cout<<" "<<x<<":"<<y;cout<<"\n";};
 print("3-axes",threeAxes);print("4-axes",fourAxes);print("axis-mask",maskHist);print("joint-count",jointCount);
}
