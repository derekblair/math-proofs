#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int main(){
 const int packets[]={0,1,2,4,8,6,9};
 string line;vector<pair<int,int>> edges;
 for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)edges.emplace_back(a,b);
 bool feasible[125]{};
 for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<5;z++){
  int counts[3]={x,y,z}; if(x+y+z>11)continue;
  if(max({x,y,z})==4){
   int i=x==4?0:(y==4?1:2),v=counts[(i+1)%3],w=counts[(i+2)%3];bool ok=false;
   for(int M=0;M<256&&!ok;M++)if(popcount((unsigned)M)==v&&(M<16||!(M&15))&&popcount((unsigned)(M&15))<=1)
    for(int N=0;N<256;N++)if(popcount((unsigned)N)==w&&(N<16||!(N&15))&&popcount((unsigned)(N&15))<=1&&popcount((unsigned)(M&N))<=1){ok=true;break;}
   if(!ok)continue;
  }
  feasible[25*x+5*y+z]=true;
 }
 while(getline(cin,line)){
  int c[3],k=0;auto pos=line.rfind('[')+1;
  while(k<3){size_t used;c[k++]=stoi(line.substr(pos),&used);pos+=used+1;}
  int z[3][4],d[4]={5,9,6,10};
  bool allowed[3][4][8];
  for(int r=0;r<3;r++)for(int a=0;a<4;a++)for(int v=0;v<8;v++)allowed[r][a][v]=true;
  for(int r=0;r<3;r++)for(int a=0;a<4;a++){
   auto [u,v]=edges.at((c[r]>>(5*a))&31);
   z[r][a]=(1<<u)|(1<<v);
   for(int f=0;f<4;f++)if(d[a]>>f&1)allowed[r][f][u]=allowed[r][f][v]=false;
  }
  vector<int> cc[3][5];int masks[3]{};
  for(int ax=0;ax<3;ax++){
   int a=(ax+1)%3,b=(ax+2)%3;
   for(int P:packets)for(int Q:packets){
    int used=0,da=0,db=0;
    for(int f=0;f<4;f++){if(P>>f&1){used|=z[a][f];da|=d[f];}if(Q>>f&1){used|=z[b][f];db|=d[f];}}
    int count=popcount((unsigned)P)+popcount((unsigned)Q);
    if(popcount((unsigned)used)!=2*count)continue;
    vector<int> slots;
    for(int f=0;f<4;f++){if(!(da>>f&1))slots.push_back(4*a+f);if(!(db>>f&1))slots.push_back(4*b+f);}
    bool dp[256]{},next[256];dp[0]=true;int n=1<<slots.size();
    for(int v=0;v<8;v++)if(!(used>>v&1)){
     int options=0;for(int i=0;i<(int)slots.size();i++)if(allowed[slots[i]/4][slots[i]%4][v])options|=1<<i;
     fill(next,next+n,false);
     for(int s=0;s<n;s++)if(dp[s])for(int j=options&~s;j;j&=j-1)next[s|(j&-j)]=true;
     copy(next,next+n,dp);
    }
    if(dp[n-1]){cc[ax][count].push_back((P<<(4*a))|(Q<<(4*b)));masks[ax]|=1<<count;}
   }
  }
  string flags(125,'0');
  for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<5;z++){
   if(!feasible[25*x+5*y+z])continue;
   bool ok=false;
   for(int a:cc[0][x]){if(ok)break;for(int b:cc[1][y]){if(ok)break;if(popcount((unsigned)(a&b))>1)continue;for(int c:cc[2][z])
    if(popcount((unsigned)(a&c))<=1&&popcount((unsigned)(b&c))<=1){ok=true;break;}
   }}
   flags[25*x+5*y+z]+=ok;
  }
  cout<<masks[0]<<' '<<masks[1]<<' '<<masks[2]<<' '<<flags<<'\n';
 }
}
