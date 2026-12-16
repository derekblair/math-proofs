#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
std::array<int,9> p{};
std::set<std::vector<int>> good;
std::uint64_t total=0, accepted=0;
bool test(){
  std::array<int,9> h{};
  std::vector<int> nonzero;
  int variants=1;
  for(int t=0;t<9;t++)if(p[t]%3){nonzero.push_back(t);variants*=3;}
  for(int x=0;x<variants;x++){
    h.fill(0);int z=x,w=0;
    for(int t=0;t<9;t++){
      int a=t/3,b=t%3,n=p[t],r=n%3;
      int phase=0;
      if(r){phase=z%3;z/=3;assert(nonzero[w++]==t);}
      for(int d=0;d<3;d++){
        int v=n/3+int((d-phase+3)%3<r);
        h[d]+=v;h[3+(d+3-a)%3]+=v;h[6+(d+3-b)%3]+=v;
      }
    }
    assert(z==0);
    bool ok=true;
    for(int i=1;i<=3;i++)for(int d=0;d<3;d++){
      int v=h[3*(i-1)+d];
      if(v<8-i||v>7+i)ok=false;
    }
    if(ok)return true;
  }
  return false;
}
void advance(){
  ++total;
  std::vector<int> a;
  for(int v:p)if(v)a.push_back(v);
  std::sort(a.begin(),a.end());
  if(!good.count(a))return;
  assert(test());++accepted;
}
void profiles(int i,int rem){
  if(i==8){p[i]=rem;advance();return;}
  for(int x=rem;x>=0;x--){p[i]=x;profiles(i+1,rem-x);}
}
int main(){
  std::ifstream src("GOOD-BALANCED-SHAPES.tsv");
  std::string line;
  while(std::getline(src,line)){
    std::vector<int> a;
    std::istringstream s(line.substr(0,line.find('\t')));
    while(std::getline(s,line,','))a.push_back(std::stoi(line));
    assert(good.insert(a).second);
  }
  assert(good.size()==281);
  profiles(0,22);
  assert(total==5852925 && accepted==1442655);
  std::cout<<"profiles "<<total<<" proven "<<accepted<<" other "<<total-accepted<<'\n';
}
