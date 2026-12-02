#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Side=bitset<32>;
using Tab=array<array<Side,32>,16>;
struct Model{int k,adj[6][6]={};};
using Deg=array<int,5>;
Side allJobs(Deg C,int e){
 Side result;
 if(e>=0)result.set(0);
 for(int s=1;s<32;s++){
   int c=__builtin_popcount((unsigned)s); if(2*c+e<0)continue;
   vector<int> p;
   for(int a=0;a<5;a++)if((s>>a)&1)p.push_back(C[a]);
   sort(p.begin(),p.end());
   bool good=true;
   for(int i=0;i<c;i++)good&=(p[i]-1-2*i<=e);
   if(good)result.set(s);
 }
 return result;
}
int main(){
 vector<Model> M;
 ifstream in("WORDS456.txt");int h,w;
 while(in>>h>>w)if(h>=5){
    Model x{h};int b=0;
    for(int i=0;i<h;i++)for(int j=i+1;j<h;j++){
      x.adj[i][j]=(w>>b++)&1;x.adj[j][i]=1-x.adj[i][j];
    }
    M.push_back(x);
 }
 Tab answer{};
 for(int h=5;h<=6;h++)for(int d=-1;d<=9-h;d++){
  Tab common;for(auto &R:common)for(auto &S:R)S.set();
  for(const auto &m:M)if(m.k==h){
    Tab feasible{};
    int p[6]={0,1,2,3,4,5};
    int lc[6]={},rc[6]={};
    for(int i=0;i<h;i++){
      for(int j=0;j<i;j++)lc[i]+=2*m.adj[j][i]-1;
      for(int j=i+1;j<h;j++)rc[i]+=2*m.adj[i][j]-1;
    }
    do {
      int f=m.adj[p[0]][p[1]]+2*m.adj[p[1]][p[2]]+4*m.adj[p[0]][p[3]]+8*m.adj[p[0]][p[4]];
      Deg a{},b{};
      for(int i=0;i<5;i++){a[i]=lc[p[i]];b[i]=rc[p[i]];}
      Side x=allJobs(a,d),y=allJobs(b,8-h-d);
      for(int i=0;i<32;i++)if(x[i])feasible[f][i]|=y;
    }while(next_permutation(p,p+h));
    for(int f=0;f<16;f++)for(int i=0;i<32;i++)common[f][i]&=feasible[f][i];
  }
  for(int f=0;f<16;f++)for(int i=0;i<32;i++)answer[f][i]|=common[f][i];
 }
 int all=0,total=0;
 for(int f=0;f<16;f++){
   int c=0,n=0;
   for(int i=1;i<32;i++)for(int j=1;j<32;j++)if(((i|j)&28)==28){
     n++;if(answer[f][i][j])c++;else cout<<"OPEN "<<f<<' '<<i<<' '<<j<<'\n';
   }
   cout<<"COUNT "<<f<<' '<<c<<' '<<n<<'\n';all+=c;total+=n;
 }
 cout<<"ALL "<<all<<' '<<total<<'\n';
}
