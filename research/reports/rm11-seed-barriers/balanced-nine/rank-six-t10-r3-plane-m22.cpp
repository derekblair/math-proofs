#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
struct Event{int q,mask,cost;};
int parity(int x){return popcount(unsigned(x))%2;}
int main(){
 vector<Event>A;
 for(int x=1;x<8;x++){
  for(int m:{3,5,6,7})A.push_back({x,m,popcount(unsigned(m))});
  if(x<4)for(int m:{1,2,4})A.push_back({x,m,4});
 }
 int T[7][3]{},H[7][3]{},changed[7]{};
 map<pair<int,int>,long long> out;map<pair<int,vector<pair<int,int>>>,int> shapes;
 array<int,3> b{};
 long long checks=0;
 function<void(int,int,int)> rec=[&](int lo,int cost,int terms){
  if(terms>=11){
   ++checks;
   bool ok=true;
   for(int i=0;i<7&&ok;i++){
    if(i==3){
     for(int t:T[i])if(t<2||t%2)ok=false;
     continue;
    }
    int c=0;
    for(int j=0;j<3;j++){
     int r=T[i][j], h=H[i][j];
     if(r==0){ok=false;break;}
     if(r==1)c+=h?8:10;
     if(r==2){if(h==1){ok=false;break;}c+=h?2:4;}
     if(r==3){
      // Three distinct spectral terms: centered inverse nonzero on 24 sites.
      // Its norm is therefore at least 24. Use magnitudes <=8 at H terms.
      int num=24*32-(16*36-32*(3-h)+64*h);
      c+=(num>0?(num+143)/144:0);
     }
    }
    if(c>12-changed[i])ok=false;
   }
   if(ok){
    out[{cost,terms}]++;
    vector<pair<int,int>> q;for(int j=0;j<3;j++)q.emplace_back(T[3][j],b[j]);
    sort(q.begin(),q.end());shapes[{cost,q}]++;
   }
  }
  for(int j=lo;j<(int)A.size();j++){
   auto[x,m,c]=A[j];if(cost+c>14)continue;
   for(int a=1;a<8;a++)if(parity(a&x)){
    changed[a-1]+=(x<4);
    for(int i=0;i<3;i++)if(m>>i&1){T[a-1][i]++;H[a-1][i]+=(x<4);}
   }
   for(int i=0;i<3;i++)b[i]+=(x<4)&&(m>>i&1);
   rec(j,cost+c,terms+popcount(unsigned(m)));
   for(int i=0;i<3;i++)b[i]-=(x<4)&&(m>>i&1);
   for(int a=1;a<8;a++)if(parity(a&x)){
    changed[a-1]-=(x<4);
    for(int i=0;i<3;i++)if(m>>i&1){T[a-1][i]--;H[a-1][i]-=(x<4);}
   }
  }
 };
 rec(0,0,0);
 assert(shapes.size()==5);
 assert((shapes[{14,{{2,2},{2,3},{2,3}}}]==36));
 assert((shapes[{14,{{4,0},{4,0},{6,0}}}]==30));
 assert((shapes[{14,{{2,3},{2,3},{4,0}}}]==18));
 assert((shapes[{14,{{4,0},{4,1},{4,1}}}]==9));
 assert((shapes[{12,{{4,0},{4,0},{4,0}}}]==1));
 cout<<checks<<endl;
 for(auto [a,n]:out)cout<<a.first<<' '<<a.second<<' '<<n<<endl;
}
