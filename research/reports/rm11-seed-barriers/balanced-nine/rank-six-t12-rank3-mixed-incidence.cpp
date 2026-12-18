#include <array>
#include <algorithm>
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
 constexpr int budget=12;
 vector<Event>A;
 for(int x=1;x<8;x++){
  for(int m:{3,5,6,7})A.push_back({x,m,popcount(unsigned(m))});
  if(x>=4)for(int m:{1,2,4})A.push_back({x,m,4});
 }
 int T[7][3]{},H[7][3]{},changed[7]{};
 map<pair<int,int>,long long> out;
 map<array<pair<int,int>,3>,long long> profiles;
 long long checks=0;
 function<void(int,int,int)> rec=[&](int lo,int cost,int terms){
  if(terms>=9){
   ++checks;
   bool ok=true;
   for(int i=0;i<7&&ok;i++){
    if(i==3){
     int c=0;
     for(int t:T[i])c+=t==1?12:t==2?6:t==3?4:0;
     if(c>24-changed[i])ok=false;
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
    array<pair<int,int>,3> p{};
    for(int j=0;j<3;j++){
     int tot=0;
     for(int i=0;i<7;i++)tot+=T[i][j];
     assert(tot%4==0);
     p[j]={T[3][j],tot/4-T[3][j]};
    }
    sort(p.begin(),p.end());
    profiles[p]++;
   }
  }
  for(int j=lo;j<(int)A.size();j++){
   auto[x,m,c]=A[j];if(cost+c>budget)continue;
   for(int a=1;a<8;a++)if(parity(a&x)){
    changed[a-1]+=(x>=4);
    for(int i=0;i<3;i++)if(m>>i&1){T[a-1][i]++;H[a-1][i]+=(x>=4);}
   }
   rec(j,cost+c,terms+popcount(unsigned(m)));
   for(int a=1;a<8;a++)if(parity(a&x)){
    changed[a-1]-=(x>=4);
    for(int i=0;i<3;i++)if(m>>i&1){T[a-1][i]--;H[a-1][i]-=(x>=4);}
   }
  }
 };
 rec(0,0,0);
 assert(checks==562821);
 const map<pair<int,int>,long long> expected{{{9,9},1},{{10,10},18},{{11,11},72},{{12,12},484}};
 assert(out==expected);
 const array<pair<int,int>,3> final_profile{{{4,0},{4,0},{4,0}}};
 assert(profiles.at(final_profile)==1);
 for(auto [p,n]:profiles)if(p!=final_profile)for(auto [a,b]:p)assert(a==0);
 cout<<checks<<" incidence templates; only the (4,0) triple can survive an all-H sector\n";
}
