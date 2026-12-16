#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using W=__uint128_t;
int id(int x,int y,int z){return 9*(x%3)+3*(y%3)+z%3;}
int mul(int a,int b){int x=a/9,y=(a/3)%3,z=a%3,u=b/9,v=(b/3)%3,w=b%3;return id(x+u,y+v,z+w+x*v);}
int lo(W x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
const uint32_t ALL=(1u<<27)-1;
struct Lab {
array<uint32_t,117> T;array<vector<int>,27> at;
vector<W> aux;array<vector<int>,117> row;
uint16_t omitted;W required;
array<W,9> chosen;vector<array<W,9>> resolutions;
void cover(uint32_t P,uint16_t used,W B){
 if(!P){assert(__builtin_popcount(used)==13);aux.push_back(B);return;}
 vector<int> best;
 for(uint32_t rem=P;rem;rem&=rem-1){
   int p=__builtin_ctz(rem);vector<int> f;
   for(int b:at[p]) if(!(used&(1u<<(b/9))) && (T[b]&P)==T[b]) f.push_back(b);
   if(f.empty())return;
   if(best.empty()||f.size()<best.size())best=move(f);
   if(best.size()==1)break; // sound; other dead point discovered later
 }
 for(int b:best)cover(P^T[b],used|(1u<<(b/9)),B|(W(1)<<b));
}
uint64_t solve(W R,int depth=0){
 if(!R){assert(depth==9);resolutions.push_back(chosen);return 1;}
 vector<int> best;
 for(W rem=R;rem;rem&=rem-1){
  int b=lo(rem);vector<int> f;
  for(int j:row[b])if((aux[j]&R)==aux[j])f.push_back(j);
  if(f.empty())return 0;
  if(best.empty()||f.size()<best.size())best=move(f);
  if(best.size()==1)break;
 }
 uint64_t n=0;for(int j:best){chosen[depth]=aux[j];n+=solve(R^aux[j],depth+1);}return n;
}
vector<int> conn(){
 uint32_t left=ALL;vector<int> result;
 while(left){
  auto S=left&-left;
  for(;;){
   auto next=S;
   for(int b=0;b<117;++b)if((omitted>>(b/9))&1)if(T[b]&S)next|=T[b];
   if(S==next)break;
   S=next;
  }
  result.push_back(__builtin_popcount(S));left^=S;
 }
 sort(result.begin(),result.end());return result;
}
};
int main(){
 Lab L;int n=0;
 vector<int> dir;
 for(int g=1;g<27;++g)if(g<mul(g,g)){
  assert(mul(mul(g,g),g)==0);
  dir.push_back(g);int cnt=0;uint32_t have=0;
  for(int a=0;a<27;++a)if(!(have>>a&1)){
   uint32_t z=(1<<a)|(1<<mul(a,g))|(1<<mul(a,mul(g,g)));
   assert(!(z&have)&&__builtin_popcount(z)==3);
   have|=z;L.T[n]=z;for(int t=0;t<27;++t)if(z>>t&1)L.at[t].push_back(n);
   ++n;++cnt;
  }
  assert(have==ALL&&cnt==9);
 }
 assert(n==117);
 for(unsigned p=0;p<27;++p)for(unsigned q=p+1;q<27;++q){
  int c=0;for(auto t:L.T)if((t>>p&1)&&(t>>q&1))++c;assert(c==1);
 }
 map<vector<int>,array<uint64_t,4>> hist;
 vector<pair<int,vector<array<W,9>>>> nonsplit, all;
 vector<int> incidence;
 for(int s=0;s<8192;++s)if(__builtin_popcount(s)==4){
  L.omitted=s; L.required=0;L.aux.clear();L.resolutions.clear();for(auto &r:L.row)r.clear();
  for(int b=0;b<117;++b)if(!(s>>(b/9)&1))L.required|=W(1)<<b;
  L.cover(ALL,s,0);
  for(unsigned j=0;j<L.aux.size();++j)for(W z=L.aux[j];z;z&=z-1)L.row[lo(z)].push_back(j);
  auto sol=L.solve(L.required);auto c=L.conn();auto &H=hist[c];++H[0];H[1]+=!L.aux.empty();H[2]+=sol>0;H[3]+=sol;
  if(sol){cout<<"resolvable "<<s<<" "<<L.aux.size()<<" "<<sol<<"\n";incidence.push_back(s);all.push_back({s,L.resolutions});if(c==vector<int>{27})nonsplit.push_back({s,L.resolutions});}
 }
 for(auto &[c,h]:hist){
  cout<<"components";for(auto x:c)cout<<" "<<x;
  cout<<": ";for(auto x:h)cout<<" "<<x;cout<<"\n";
 }

 // Compare with actual Example 8.3 labels [x:y:z+xy] and lines,
 // not merely an abstract 13-block design.
 vector<int> actual_lines;
 for(int f=1;f<27;++f){
  int a=f/9,b=f/3%3,c=f%3;
  int f2=id(2*a,2*b,2*c);
  if(f>f2)continue;
  int s=0;
  for(int j=0;j<13;++j){
   int g=dir[j],x=g/9,y=g/3%3,z=g%3;
   if((a*x+b*y+c*(z+x*y))%3==0)s|=1<<j;
  }
  assert(__builtin_popcount(s)==4);actual_lines.push_back(s);
 }
 sort(actual_lines.begin(),actual_lines.end());
 assert(actual_lines==incidence);
 assert(incidence.size()==13 && nonsplit.size()==9);

 for(unsigned x=0;x<incidence.size();++x)for(unsigned y=x+1;y<incidence.size();++y)
   assert(__builtin_popcount(incidence[x]&incidence[y])==1);
 auto compatible=[](auto &x,auto &y){
  for(auto a:x)for(auto b:y)if(W z=a&b; z&(z-1))return false;
  return true;
 };

 map<pair<int,int>,array<uint64_t,2>> pairs;
 map<pair<int,int>,vector<vector<bool>>> split_adj;
 vector<int> split_idx;
 for(size_t i=0;i<all.size();++i)for(size_t j=i+1;j<all.size();++j){
  const int x=all[i].second.size(),y=all[j].second.size();
  const int a=min(x,y),b=max(x,y);
  auto &q=pairs[{a,b}];++q[0];uint64_t n=0;
  if(a==375){
   auto &M=split_adj[{int(i),int(j)}];
   M.assign(x,vector<bool>(y));
   for(int u=0;u<x;++u)for(int v=0;v<y;++v)
    n+=(M[u][v]=compatible(all[i].second[u],all[j].second[v]));
   assert(n==54);
  }else{
   for(auto &X:all[i].second)for(auto &Y:all[j].second)n+=compatible(X,Y);
   assert(n==0);
  }
  q[1]+=n;
 }
 for(auto [p,h]:pairs)cout<<"all pair kinds "<<p.first<<" "<<p.second<<" "<<h[0]<<" "<<h[1]<<"\n";
 for(int i=0;i<13;++i)if(all[i].second.size()==375)split_idx.push_back(i);
 assert(split_idx.size()==4);
 int split_triples=0;uint64_t comp_split_triples=0;
 for(int i:split_idx)for(int j:split_idx)for(int k:split_idx)if(i<j&&j<k){
  ++split_triples;uint64_t good=0;
  auto &A=split_adj.at({i,j}),&B=split_adj.at({i,k}),&C=split_adj.at({j,k});
  for(int x=0;x<375;++x)for(int y=0;y<375;++y)if(A[x][y])
   for(int z=0;z<375;++z)good+=B[x][z]&&C[y][z];
  cout<<"split triple "<<all[i].first<<" "<<all[j].first<<" "<<all[k].first<<" "<<good<<"\n";
  comp_split_triples+=good;
 }
 assert(split_triples==4 && comp_split_triples==0);

 using Adj=array<array<bool,81>,81>;
 map<pair<int,int>,Adj> C;
 for(int i=0;i<9;++i)for(int j=i+1;j<9;++j){
  assert(nonsplit[i].second.size()==81 && nonsplit[j].second.size()==81);
  auto& M=C[{i,j}];uint64_t n=0;
  for(int x=0;x<81;++x)for(int y=0;y<81;++y)
    n+=(M[x][y]=compatible(nonsplit[i].second[x],nonsplit[j].second[y]));
  cout<<"pair "<<nonsplit[i].first<<" "<<nonsplit[j].first<<" "<<n<<"\n";
 }
 int tc=0;uint64_t good=0;
 for(int i=0;i<9;++i)for(int j=i+1;j<9;++j)for(int k=j+1;k<9;++k)
 if(nonsplit[i].first&nonsplit[j].first&nonsplit[k].first){
  ++tc;uint64_t n=0;
  for(int x=0;x<81;++x)for(int y=0;y<81;++y)if(C.at({i,j})[x][y])
   for(int z=0;z<81;++z)n+=C.at({i,k})[x][z]&&C.at({j,k})[y][z];
  cout<<"triple "<<nonsplit[i].first<<" "<<nonsplit[j].first<<" "<<nonsplit[k].first<<" "<<n<<"\n";
  good+=n;
 }
 cout<<"triple total "<<tc<<" "<<good<<"\n";

}
