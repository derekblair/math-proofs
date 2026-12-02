#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
bool D(int x){return x>=4&&!(x&(x-1));}
int main(){
 vector<int> V;
 array<vector<int>,3> W;
 for(int x=3;x<=527;++x)if(!D(x+2)){
  V.push_back(x);
  for(int j=-1;j<=1;++j)if(D(x+j))W[j+1].push_back(x);
 }
 auto ok=[&](int x){return x>=3&&x<=527&&!D(x+2);};
 set<array<int,5>> output;
 for(int a:W[0])for(int b:W[1])for(int c:W[2]){
  assert(a!=b&&b!=c&&a!=c);
  auto rest=[&](int x){return ok(x)&&x!=a&&x!=b&&x!=c;};
  auto examine=[&](int x,int y){
   if(x==y)return;
   array<int,5>S={a,b,c,x,y};sort(S.begin(),S.end());
   int L=S[4],even=0;
   for(int j=0;j<4;++j)even+=(L-S[j])%2==0;
   int d=S[1]-S[0];
   bool ap=(S[2]-S[1]==d&&S[3]-S[2]==d&&S[4]-S[3]==d);
   if(even>3||L+1>(ap?4:3)*4*(2*(even+1)+5*(even+2)))return;
   bool A=false,B=false;
   for(int j=0;j<5;++j)for(int k=0;k<j;++k){A|=D(S[j]+S[k]-1);B|=D(S[j]+S[k]+1);}
   if(!A||!B)return;
   bool shape=L-S[3]==1;
   for(int t=5;t<L&&!shape;++t)if(!D(t)&&!D(t+1))
    shape=binary_search(S.begin(),S.end(),L-t+1)&&binary_search(S.begin(),S.end(),L-t+2);
   if(shape)output.insert(S);
  };
  if(abs(a-b)==1||abs(a-c)==1||abs(b-c)==1){
   for(int x:V)if(rest(x))for(int y:V){if(y>=x)break;if(rest(y))examine(x,y);}
  }else{
   for(int r:{a,b,c})for(int t:{r-1,r+1})if(rest(t))for(int y:V)if(rest(y))examine(t,y);
   for(int x:V)if(rest(x)&&rest(x+1))examine(x,x+1);
  }
 }
 vector<array<int,5>> O(output.begin(),output.end());
 sort(O.begin(),O.end(),[](auto a,auto b){return a[4]!=b[4]?a[4]<b[4]:a<b;});
 for(auto S:O){for(int i=0;i<5;++i)cout<<S[i]<<(i==4?'\n':' ');}
}
