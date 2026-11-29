#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <cstdint>
using namespace std;
using W=uint64_t;
using T=array<int,3>;using S=array<T,8>;
const W ONE=1,ALL=(ONE<<48)-1;
vector<T> tr;vector<W> used;array<vector<int>,48> at;
S A;set<S> seen;
uint64_t count0=0,nodes=0;
int delta(int a,int b){int d=(b-a+13)%13;return min(d,13-d);}
int code(int a,int b){
 assert(a<b);
 if(a<13&&b<13)return delta(a,b)-1;
 if(a>=13)return 6+delta(a%13,b%13)-1;
 int d=(b%13-a+13)%13;
 return d==0?-1:12+d-1;
}
int point(int a){assert(a!=0&&a!=13&&a<26);return a<13?a-1:a-2;}
S action(const S& a,int v,bool sw){
 S b=a;
 for(auto &t:b){
   for(int &x:t) x=((x/13)^sw)*13+(x%13)*v%13;
   sort(t.begin(),t.end());
 }
 sort(b.begin(),b.end());
 return b;
}
void go(W M,int i){
 ++nodes;
 if(!M){
  assert(i==8);++count0;
  S x=A;sort(x.begin(),x.end());
  for(int v=1;v<13;v++)for(int b=0;b<2;b++)if(action(x,v,b)<x)return;
  auto [p,fresh]=seen.insert(x);assert(fresh);return;
 }
 size_t best=99999;vector<int> ops;
 for(W m=M;m;m&=m-1){
  vector<int> L;
  for(int j:at[countr_zero(m)])if((used[j]&M)==used[j]){L.push_back(j);if(L.size()>=best)break;}
  if(L.size()<best){ops=move(L);best=ops.size();if(best<=1)break;}
 }
 for(int j:ops){A[i]=tr[j];go(M^used[j],i+1);}
}
int cyclic(int p,int k){return p==26?p:(p/13)*13+(p%13+k)%13;}
int main(int argc,char** argv){
 assert(argc==2);filesystem::create_directories(argv[1]);
 vector<int> E;for(int j=1;j<26;j++)if(j!=13)E.push_back(j);
 for(int a:E)for(int b:E)if(a<b)for(int c:E)if(b<c){
   int u=code(a,b),v=code(a,c),w=code(b,c);
   if(min({u,v,w})<0||u==v||v==w||u==w)continue;
   W s=(ONE<<point(a))|(ONE<<point(b))|(ONE<<point(c))|(ONE<<(24+u))|(ONE<<(24+v))|(ONE<<(24+w));
   int i=tr.size();tr.push_back({a,b,c});used.push_back(s);
   for(W q=s;q;q&=q-1)at[countr_zero(q)].push_back(i);
 }
 go(ALL,0);
 cerr<<"canonical choices "<<tr.size()<<", exact nodes "<<nodes<<", raw "<<count0<<", canonical systems "<<seen.size()<<endl;
 int f=0;for(const auto&S:seen){
  char file[64];snprintf(file,sizeof(file),"%06d.sts",++f);ofstream out(filesystem::path(argv[1])/file);
  int pair[27][27]={};
  for(int k=0;k<13;k++){
   vector<T> C(S.begin(),S.end());C.push_back({0,13,26});int point[27]={};
   for(auto &t:C){
     for(int &x:t){x=cyclic(x,k);++point[x];}
     sort(t.begin(),t.end());
     for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)++pair[t[i]][t[j]];
     out<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
   }
   for(int u=0;u<27;u++)assert(point[u]==1);
  }
  for(int a=0;a<27;a++)for(int b=a+1;b<27;b++)assert(pair[a][b]==1);
 }
}
