#include "shape.h"
#include <iostream>
#include <string>
#include <unordered_map>
using namespace std;
using Count=__uint128_t;
string str(Count x){
 if(x==0)return "0";
 string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;
}
struct Ideals {
 vector<U> pred;
 unordered_map<U,Count> memo;
 Count visit(U m){
  if(!m)return 1;
  if(auto z=memo.find(m);z!=memo.end())return z->second;
  Count c=0;for(U t=m;t;){int i=pop(t);if(!(m&pred[i]))c+=visit(m^bit(i));}
  return memo.emplace(m,c).first->second;
 }
 Count count(const vector<U>& p,int i=-1,int j=-1){
  pred=p;
  if(i>=0)pred[j]|=bit(i);
  memo.clear();
  return visit(bit(pred.size())-1);
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;string s=argv[1];Shape shape(s);
 Ideals solver;
 for(U A,B,M;cin>>A>>B>>M;){
  vector<U> pred(5+sz(A)+sz(B)+sz(M));
  copy(shape.before.begin(),shape.before.end(),pred.begin());
  int idx=5;
  for(U a=A;a;){int mask=pop(a);pred[idx++]=mask;}
  for(U b=B;b;){for(U mask=pop(b);mask;)pred[pop(mask)]|=bit(idx);++idx;}
  for(auto [d,u]:shape.chosen(M)){
   pred[idx]=d;
   for(U mask=u;mask;)pred[pop(mask)]|=bit(idx);
   ++idx;
  }
  auto Z=solver.count(pred);assert(Z>0);
  bool found=false;
  for(int i=0;i<idx&&!found;++i)for(int j=i+1;j<idx;++j){
   auto P=solver.count(pred,i,j);
   if(Z<=3*P&&3*P<=2*Z){
    cout<<s<<" "<<A<<" "<<B<<" "<<M<<" "<<idx<<" "<<str(Z)<<" "<<i<<" "<<j<<" "<<str(P)<<"\n";
    found=true;break;
   }
  }
  if(!found)return 3;
 }
}
