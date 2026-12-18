#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
struct Event{int q,mask,eight,cost;};
int parity(int x){return popcount(unsigned(x))%2;}
int main(){
 vector<Event>A;
 for(int x=1;x<8;x++){
  for(int m:{3,5,6,7}){
   if(x<4||m==7)A.push_back({x,m,0,popcount(unsigned(m))});
   else for(int r:{1,2,4})if(r&m)A.push_back({x,m,r,2});
  }
  if(x>=4)for(int m:{1,2,4})A.push_back({x,m,0,4});
 }
 int T[7][3]{},H[7][3]{},V[7][3]{},changed[7]{},load[8]{};
 map<array<pair<int,int>,3>,long long> out;
 long long checks=0;
 function<void(int,int,int)> rec=[&](int lo,int cost,int terms){
  if(terms>=9){
   ++checks;
   bool ok=true;
   for(int i=0;i<7&&ok;i++){
    bool allH=i==3;
    int c=0,cap=0;
    for(int j=0;j<3;j++){
     int r=T[i][j],h=H[i][j],v=V[i][j],lb=0,ub=0;
     if(!r){
      if(!allH){ok=false;break;}
     }else if(r==1)lb=ub=allH?(v?12:15):h?(v?8:11):10;
     else if(r==2){
      if(h==1||v==1){ok=false;break;}
      lb=ub=allH?(v?8:6):h?(v?4:2):4;
     }else {
      int sq=(allH?0:576)-32*(r-h)+16*h+48*v;
      int num=(r==3?24:0)*32-sq;
      lb=num>0?(num+143)/144:0;
      ub=(allH?24:12)-changed[i];
     }
     c+=lb;cap+=ub;
    }
    int total=(allH?24:12)-changed[i];
    if(total<c||total>cap)ok=false;
   }
   if(ok){
    array<pair<int,int>,3> p{};
    for(int j=0;j<3;j++){
     int tot=0;for(int i=0;i<7;i++)tot+=T[i][j];
     assert(tot%4==0);
     p[j]={T[3][j],tot/4-T[3][j]};
    }
    sort(p.begin(),p.end());out[p]++;
   }
  }
  for(int j=lo;j<(int)A.size();j++){
   auto[x,m,v,c]=A[j];
   if(cost+c>16||load[x]>=(x<4?8:6))continue;
   load[x]++;
   for(int a=1;a<8;a++)if(parity(a&x)){
    changed[a-1]+=(x>=4);
    for(int i=0;i<3;i++)if(m>>i&1){T[a-1][i]++;H[a-1][i]+=(x>=4);V[a-1][i]+=(v>>i&1);}
   }
   rec(j,cost+c,terms+popcount(unsigned(m)));
   for(int a=1;a<8;a++)if(parity(a&x)){
    changed[a-1]-=(x>=4);
    for(int i=0;i<3;i++)if(m>>i&1){T[a-1][i]--;H[a-1][i]-=(x>=4);V[a-1][i]-=(v>>i&1);}
   }
   load[x]--;
  }
 };
 rec(0,0,0);
 assert(checks==184964800&&out.size()==76);
 map<int,long long> mins;
 set<pair<int,int>> min_types;
 for(auto [p,n]:out){
  int e=16;
  for(auto [h,c]:p)e=min(e,h+c);
  mins[e]+=n;
  for(auto [h,c]:p)if(h+c==e)min_types.emplace(h,c);
 }
 const map<int,long long> expected{{2,1170},{3,11928},{4,21711},{5,8142}};
 const set<pair<int,int>> types{{0,2},{0,3},{0,4},{1,3},{1,4},{2,2},{2,3},{3,0},{3,2},{4,0},{4,1},{5,0}};
 assert(mins==expected&&min_types==types);
 cout<<checks<<" trials; 42951 surviving templates in 76 profiles; 12 minimum-row types\n";
}
