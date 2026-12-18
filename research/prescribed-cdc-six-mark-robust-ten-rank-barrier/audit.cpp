#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

int main(int argc,char**argv){
 assert(argc==2);
 ifstream in(argv[1]);int n,k,b;in>>n>>k>>b;
 assert(n==26&&k==10&&b==4);
 vector<vector<int>> G(n);
 vector<int> tag(n,-1),mark(n,-1);
 for(int i=0;i<n-1;i++){
  int u,v;in>>u>>v;G[u].push_back(v);G[v].push_back(u);
 }
 for(int i=0;i<k;i++){int u,v;in>>u>>v;tag[u]=v;}
 for(int i=0;i<b;i++){int u,v;in>>u>>v;mark[u]=v;}
 vector<pair<int,int>> E;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)
  if(pair{a,b}!=pair{0,1}&&pair{a,b}!=pair{0,2}&&pair{a,b}!=pair{1,3}&&pair{a,b}!=pair{2,3}&&pair{a,b}!=pair{4,5})E.emplace_back(a,b);
 assert(E.size()==10);
 map<int,int> cuts;int visited=0;
 for(int m=1;m<32;m++){
  auto visit=[&](auto self,int u,int p)->array<int,2>{
   array<int,2>D{};
   for(int s=0;s<2;s++){
    if(tag[u]>=0){auto[a,b]=E[tag[u]];D[s]=(s!=int(m>>a&1))+(s!=int(m>>b&1));}
    if(mark[u]>=0)D[s]=(s!=int(m>>mark[u]&1))?10000:0;
   }
   for(int v:G[u])if(v!=p){
    auto Z=self(self,v,u);
    for(int s=0;s<2;s++)D[s]+=min(Z[s],1+Z[1-s]);
   }
   return D;
  };
  auto d=visit(visit,0,-1);cuts[min(d[0],d[1])]++;
 }
 assert((cuts==map<int,int>{{4,6},{6,1},{7,10},{8,7},{9,4},{10,3}}));
 vector<int> order;vector<vector<int>> children(n);
 auto orient=[&](auto self,int u,int p)->void{
  order.push_back(u);
  for(int v:G[u])if(v!=p){children[u].push_back(v);self(self,v,u);}
 };
 orient(orient,0,-1);
 assert(order.size()==n&&children[0].size()==1);
 vector<int> hue(n);
 bitset<1024> good;array<int,11> rank{};
 auto score=[&](){
  array<int,10> span{};
  int score=0,aff=0;
  for(int i=0;i<n;i++){
   if(mark[i]>=0)aff^=(hue[i]<<(2*mark[i]))&1023;
   if(tag[i]<0)continue;
   auto[a,b]=E[tag[i]];int c=hue[i];
   int t=(c==3?1:3),u=c^t;
   aff^=((t<<(2*a))^(u<<(2*b)))&1023;
   int col=((c<<(2*a))^(c<<(2*b)))&1023;
   while(col){
    int j=bit_width(unsigned(col))-1;
    if(span[j])col^=span[j];else {span[j]=col;++score;break;}
   }
  }
  rank[score]++;
  vector<int> R{aff};
  for(int q:span)if(q){
   int len=R.size();
   for(int j=0;j<len;j++)R.push_back(R[j]^q);
  }
  assert(R.size()==(1u<<score));
  for(int q:R)good.set(q);
 };
 auto enumerate=[&](auto self,int j)->void{
  if(j==n){score();return;}
  int u=order[j];
  if(children[u].empty()){self(self,j+1);return;}
  assert(children[u].size()==2);
  for(int c=1;c<=3;c++)if(c!=hue[u]){
   hue[children[u][0]]=c;hue[children[u][1]]=c^hue[u];
   self(self,j+1);
  }
 };
 for(int h=1;h<=3;h++){hue[0]=hue[children[0][0]]=h;enumerate(enumerate,1);}
 assert(rank[8]==2928&&rank[9]==9360&&rank[10]==0&&good.all());
 cout<<"independent proper colouring audit ranks 8:2928 9:9360 full-rank:0, all affine targets 1024, marked minimum cut 4\n";
}
