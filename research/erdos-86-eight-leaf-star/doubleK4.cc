#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=__uint128_t;
U bit(int j){return U(1)<<j;}
int pop(U a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
int low(U a){if(uint64_t(a))return countr_zero(uint64_t(a));return 64+countr_zero(uint64_t(a>>64));}
int dist(int x,int y){return popcount(unsigned(x^y));}
int V[2][128],I[256],P[256];
U ban[2][128][2],avail[2];
int gs[2][128];
using Quad=array<int,4>;
const Quad K0={0,3,5,6};
Quad K1;
vector<int> S[2];
uint64_t nodes, solutions;
ofstream out;
bool emit;
void dfs(U A,U B,int left,int right){
 int na=pop(A),nb=pop(B);
 if(na<left||nb<right)return;
 nodes++;
 if(!left&&!right){
  ++solutions;
  if(emit){
   out<<'[';
   for(int x:K0)out<<x<<',';
   for(int x:K1)out<<x<<',';
   for(int x:S[0])out<<x<<',';
   for(size_t i=0;i<S[1].size();++i)out<<S[1][i]<<(i+1==S[1].size()?"]\n":",");
  }
  return;
 }
 auto groups=[](U a,int s){uint32_t mask=0;for(;a;a&=(a-1))mask|=1u<<gs[s][low(a)];return popcount(mask);};
 if(left>groups(A,0)||right>groups(B,1))return;
 bool chooseRight=(!left)||(right&&nb*left<na*right);
 if(!chooseRight){
  for(int k=na;k>=left;--k){
   int v=low(A);A&=A-1;
   S[0].push_back(V[0][v]);dfs(A&~ban[0][v][0],B&~ban[0][v][1],left-1,right);S[0].pop_back();
  }
 }else{
  for(int k=nb;k>=right;--k){
   int v=low(B);B&=B-1;
   S[1].push_back(V[1][v]);dfs(A&~ban[1][v][0],B&~ban[1][v][1],left,right-1);S[1].pop_back();
  }
 }
}
set<Quad> seen;
vector<array<int,256>> maps;
void gen(){
 array<int,3> p={0,1,2};
 do{
  array<int,5> q={3,4,5,6,7};
  do{
   array<int,8> a={p[0],p[1],p[2],q[0],q[1],q[2],q[3],q[4]};
   array<int,256> map;
   for(int x=0;x<256;++x){int y=0; for(int j=0;j<8;++j)if(x&(1<<j))y|=1<<a[j];map[x]=y;}
   maps.push_back(map);
  }while(next_permutation(q.begin(),q.end()));
 }while(next_permutation(p.begin(),p.end()));
}
void done(Quad Q){
 sort(Q.begin(),Q.end());
 if(seen.count(Q))return;
 for(int x:K0)for(int y:Q)if(dist(x,y)==1)return;
 for(auto const& a:maps)for(int t:K0){
  Quad s;
  for(int i=0;i<4;++i)s[i]=a[Q[i]]^t;
  sort(s.begin(),s.end());seen.insert(s);
 }
 K1=Q;
 avail[0]=avail[1]=0;
 int d[2]={7,(Q[0]^Q[1])|(Q[0]^Q[2])|(Q[0]^Q[3])};
 for(int s=0;s<2;++s){
   for(int i=0;i<128;++i){
    int x=V[s][i];bool ok=true;
    for(int y:K0)if(dist(x,y)<=(s==0?2:1))ok=false;
    for(int y:K1)if(dist(x,y)<=(s==1?2:1))ok=false;
    if(ok)avail[s]|=bit(i);
    gs[s][i]=0;
    for(int j=0,k=0;j<8;++j)if(!(d[s]&(1<<j))){if(x&(1<<j))gs[s][i]|=1<<k;++k;}
   }
 }
 solutions=nodes=0;
 dfs(avail[0],avail[1],8,8);
 cout<<Q[0]<<','<<Q[1]<<','<<Q[2]<<','<<Q[3]<<' '<<pop(avail[0])<<' '<<pop(avail[1])<<' '<<nodes<<' '<<solutions<<endl;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 emit=string(argv[1])!="-";
 if(emit)out.open(argv[1]);
 int n[2]={0,0};
 for(int x=0;x<256;++x){int s=dist(x,0)&1;P[x]=s;I[x]=n[s];V[s][n[s]++]=x;}
 for(int x=0;x<256;++x)for(int y=0;y<256;++y)
  if(dist(x,y)<=(P[x]==P[y]?2:1))ban[P[x]][I[x]][P[y]]|=bit(I[y]);
 gen();
 for(int x=0;x<256;++x)if(P[x]){
  for(int i=0;i<8;++i)for(int j=i+1;j<8;++j)for(int k=j+1;k<8;++k)
   done({x,x^(1<<i)^(1<<j),x^(1<<i)^(1<<k),x^(1<<j)^(1<<k)});
 }
}
