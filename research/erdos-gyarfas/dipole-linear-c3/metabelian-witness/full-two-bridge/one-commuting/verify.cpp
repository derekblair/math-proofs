#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
void need(bool p){if(!p) abort();}
int main(int argc,char**argv){
 int n=argc==2?atoi(argv[1]):1360, q=4*n;
 vector<vector<int>> e(q); vector<int> v(n), inverse(n,-1);
 auto L=[&](int r,int i){return 2*r*n+i;};
 auto R=[&](int r,int i){return (2*r+1)*n+i;};
 auto add=[&](int a,int b){
  need(a>=0&&b>=0&&a<q&&b<q&&a!=b&&find(e[a].begin(),e[a].end(),b)==e[a].end());
  e[a].push_back(b);e[b].push_back(a);
 };
 for(int i=0;i<n;i++){need(bool(cin>>v[i])&&v[i]>=0&&v[i]<n&&inverse[v[i]]<0);inverse[v[i]]=i;}
 int surplus;need(!(cin>>surplus));
 for(int i=0;i<n;i++){
  for(int r=0;r<2;r++){add(L(r,i),R(r,i));add(L(r,i),R(r,(i+1)%n));}
  add(L(0,i),R(1,i));add(L(1,i),R(0,v[i]));
 }
 for(auto s:e)need(s.size()==3);
 auto C=[&](int i){return v[(inverse[i]+1)%n];};
 bool second=false;for(int i=0;i<n;i++)if(C((i+1)%n)!=(C(i)+1)%n)second=true;need(second);
 auto cycle=[&](vector<int> a,int length){
  need(a.size()==size_t(length));
  for(int i=0;i<length;i++) {
   need(find(a.begin(),a.begin()+i,a[i])==a.begin()+i);
   need(find(e[a[i]].begin(),e[a[i]].end(),a[(i+1)%length])!=e[a[i]].end());
  }
 };
 cycle({L(0,0),R(0,1),L(0,1),R(1,1),L(1,0),R(1,0)},6);
 vector<int> w={L(1,0),R(1,1),L(0,1)};
 for(int i=2;i<=16;i++){w.push_back(R(0,i));if (i<16)w.push_back(L(0,i));}
 cycle(w,32);
 array<uint64_t,17> count{};vector<uint8_t> seen(q);
 for(int root=0;root<q;root++){
  seen[root]=1;
  auto dfs=[&](auto&& self,int a,int depth)->void{
   for(int b:e[a]){
    if(b==root){if(depth>=3)count[depth+1]++;continue;}
    if(depth<15&&b>root&&!seen[b]){
     seen[b]=1;self(self,b,depth+1);seen[b]=0;
    }
   }
  };
  dfs(dfs,root,0);seen[root]=0;
 }
 for(int k=4;k<=16;k+=2){need(count[k]%2==0);cout<<"C"<<k<<"="<<count[k]/2<<" ";}
 cout<<"C32 literal witness checks; second commutation fails\n";
 need(count[4]==0&&count[8]==0&&count[16]==0);
}
