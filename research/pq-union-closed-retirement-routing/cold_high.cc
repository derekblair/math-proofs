#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=__uint128_t;
U parse(const std::string& s){U z=0; for(char c:s)z=10*z+(c-'0');return z;}
int main(){
 std::vector<int>S;
 for(int z=4095;z>=0;--z)if(__builtin_popcount(z)==6&&S.size()<512)S.push_back(z);
 std::ifstream file("count.out");
 std::string tag,v_s,e_s,c_s;
 int d,n=0;
 while(file>>tag&&tag=="block"){
   file>>d>>v_s>>e_s>>c_s;
   if(__builtin_popcount(d)<=6)continue;
   std::vector<int>P,L;
   for(int s:S)P.push_back(s&d);
   std::sort(P.begin(),P.end());
   P.erase(std::unique(P.begin(),P.end()),P.end());
   for(int x=0;x<=d;++x)if(!(x&~d)){
     int u=0;
     for(int s:P)if(!(s&~x)){u|=s;if(u==x)break;}
     if(u==x)L.push_back(x);
   }
   int size=L.size();
   assert(L[0]==0&&L.back()==d);
   std::vector<std::vector<int>>down(size),up(size);
   std::vector<std::pair<int,int>> edges;
   int indeg=0;
   for(int i=0;i<size;i++)for(int j=i;j<size;j++)if(!(L[i]&~L[j])){
     down[j].push_back(i);up[i].push_back(j);
     if(i==j)continue;
     // Independent cover test: every proper submask interval intermediate forbidden.
     int D=L[j]^L[i];
     for(int T=(D-1)&D;;T=(T-1)&D){
       if(!T){edges.emplace_back(i,j);indeg+=(j==size-1);break;}
       if(std::binary_search(L.begin(),L.end(),L[i]|T))break;
     }
   }
   std::vector<std::vector<U>>A(32,std::vector<U>(size,1)),B=A;
   for(int r=1;r<32;r++)for(int j=0;j<size;j++){
      U A_sum=0,B_sum=0;
      for(int z:up[j])A_sum+=A[r-1][z];
      for(int z:down[j])B_sum+=B[r-1][z];
      A[r][j]=A_sum;B[r][j]=B_sum;
   }
   U E=0;
   for(auto [i,j]:edges)for(int k=0;k<31;k++)E+=A[k][j]*B[30-k][i];
   E-=indeg;
   U V=A[31][0]-1;
   assert(V==parse(v_s)&&E==parse(e_s)&&E-V+1==parse(c_s));
   ++n;
 }
 assert(n==1586);
 std::cout<<"All additional high-dimensional fixture blocks checked: "<<n<<"\n";
}
