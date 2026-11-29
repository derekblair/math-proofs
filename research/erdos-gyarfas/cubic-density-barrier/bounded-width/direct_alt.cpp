#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <iostream>
using U=uint64_t;
std::vector<int> deg;
std::vector<std::vector<int>> links;
std::array<U,12> count{};
bool forbidden(int root,int v,int depth,U used){
 if(depth>=8)return false;
 for(int w:links[v]){
  if(w==root&&(depth==3||depth==7))return true;
  if(!(used&(1ULL<<w))&&forbidden(root,w,depth+1,used|(1ULL<<w)))return true;
 }
 return false;
}
void tree(int depth){
 ++count[depth];
 if(depth==11)return;
 int z=deg.size();
 for(int i=0;i<z;i++)if(deg[i])for(int j=i+1;j<z;j++)if(deg[j]){
  links[i].push_back(z);links[j].push_back(z);links.push_back({i,j});
  if(!forbidden(z,z,0,1ULL<<z)){
   --deg[i];--deg[j];deg.push_back(2);tree(depth+1);deg.pop_back();++deg[i];++deg[j];
  }
  links.pop_back();links[i].pop_back();links[j].pop_back();
 }
}
void build(int w,int lo){
 if(!w){links.assign(deg.size(),{});tree(0);}
 for(int i=lo;i<=w;i++){deg.push_back(i);build(w-i,i);deg.pop_back();}
}
int main(){
 build(6,1);
 std::array<U,12> expected={11,49,327,2078,11529,55058,226296,787108,1909116,2046252,294480,0};
 for(auto n:count)std::cout<<n<<' ';
 if(count!=expected){std::cout<<"census differs\n";return 1;}
 std::cout<<"PASS independent actual new-cycle check\n";
}
