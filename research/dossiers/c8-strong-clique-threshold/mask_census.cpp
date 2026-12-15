#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int main(){
 int b[7][7]{},k=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)b[i][j]=b[j][i]=1<<k++;
 array<vector<unsigned>,8> bank;
 for(int r:{4,6,7}){
  array<int,7> p{};iota(p.begin(),p.end(),0);
  do{
   if(!is_sorted(p.begin()+r,p.end()))continue;
   if(p[0]!=*min_element(p.begin(),p.begin()+r)||p[1]>=p[r-1])continue;
   unsigned q=0;for(int i=0;i<r;i++)q|=b[p[i]][p[(i+1)%r]];
   bank[r].push_back(q);
  }while(next_permutation(p.begin(),p.end()));
  sort(bank[r].begin(),bank[r].end());assert(adjacent_find(bank[r].begin(),bank[r].end())==bank[r].end());
 }
 assert(bank[4].size()==105&&bank[6].size()==420&&bank[7].size()==360);
 array<int,8> matched{};array<int,22> last{};
 for(unsigned F=1;F<(1u<<21);F++){
  int a=0;
  for(int r:{4,7,6}){
   if(any_of(bank[r].begin(),bank[r].end(),[&](auto q){return bc(F&q)==8-r;})){a=r;break;}
  }
  matched[a]++;if(a==6)last[bc(F)]++;
 }
 assert(matched[0]==0&&matched[4]==1933712&&matched[7]==162907&&matched[6]==532);
 assert(last[6]==7&&last[7]==105&&last[8]==315&&last[9]==105);
 cout<<matched[4]<<' '<<matched[7]<<' '<<matched[6]<<" zero survivors\n";
}
