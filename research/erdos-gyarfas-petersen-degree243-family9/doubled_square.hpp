#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
vector<int> G[120];int half,root,n,maxHalf;
struct C{vector<int>w;U bits;};vector<C> C0;vector<int>w;
bool exists;vector<int>P,Q,aux;
void enum_cycles(int x,U mask){
 int d=w.size();
 for(int y:G[x]){
  if(y==root){if(d==2*half&&w[1]<x)C0.push_back({w,mask});continue;}
  if(y<root||(mask>>y&1)||d>=2*half)continue;
  w.push_back(y);enum_cycles(y,mask|U(1)<<y);w.pop_back();
 }
}
bool path2(int x,int g,int left,U mask){
 if(x==g)return left==0;
 if(left<=0)return false;
 for(int y:G[x])if((y==g)||(mask>>y&1)==0){
  Q.push_back(y);
  if(path2(y,g,left-1,mask|(U(1)<<y)))return true;
  Q.pop_back();
 }
 return false;
}
bool path1(int x,int g,U used,int a,int b){
 int l=P.size()-1;
 if(x==g){Q={a};return l==half&&path2(a,b,half,used);}
 if(l>=half)return false;
 for(int y:G[x])if((y==g)||(used>>y&1)==0){
  P.push_back(y);
  if(path1(y,g,used|(U(1)<<y),a,b))return true;
  P.pop_back();
 }
 return false;
}
