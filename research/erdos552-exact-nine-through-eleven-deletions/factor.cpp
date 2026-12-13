#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint32_t;
int b;
std::array<U,10> adj, sq, slots;
std::array<std::array<int,2>,11> ex_score;
std::array<int,10> ord;
std::vector<std::pair<int,int>> E;
uint64_t cores=0;
int attach(int pos,int groups,int tot,int incumbent) {
 if(pos==b)return std::max(tot,incumbent);
 if(tot+b-pos<=incumbent)return incumbent;
 int v=ord[pos];
 for(int j=0;j<groups;j++){
  auto s=slots[j];
  if(s&sq[v])continue;
  slots[j]=s|(1u<<v);
  incumbent=attach(pos+1,groups,tot+1,incumbent);
  slots[j]=s;
  if(!s)break;
 }
 return attach(pos+1,groups,tot,incumbent);
}
void process(int m) {
 ++cores;
 for(int a=2;a<=10-b;a++) {
  bool needs=false;
  for(int n=0;n<=1;n++){
   int r=b+a+n;
   if(r<9||r>10)continue;
   if(m+n*(a-1)>ex_score[a][n])needs=true;
  }
  if(!needs)continue;
  if(a<b){
   for(int i=0;i<b;i++){
    U mask=adj[i];
    for(U w=adj[i];w;w&=w-1)mask|=adj[std::countr_zero(w)];
    sq[i]=mask;
    ord[i]=i;
   }
   for(int i=0;i<b;i++)for(int j=i+1;j<b;j++)
    if(std::popcount(sq[ord[j]])>std::popcount(sq[ord[i]]))std::swap(ord[j],ord[i]);
  }
  const int k=a>=b?b:attach(0,a,0,0);
  for(int n=0;n<=1;n++){
   int r=b+a+n;
   if(r>=9&&r<=10)ex_score[a][n]=std::max(ex_score[a][n],m+k+n*a-b-n);
  }
 }
}
void scan(int i,int m) {
 if(i==(int)E.size()){process(m);return;}
 auto [u,v]=E[i];
 bool ok=true;
 for(U w=adj[u];w;w&=w-1)if(adj[std::countr_zero(w)]&adj[v]){ok=false;break;}
 if(ok){adj[u]^=1u<<v;adj[v]^=1u<<u;scan(i+1,m+1);adj[u]^=1u<<v;adj[v]^=1u<<u;}
 scan(i+1,m);
}
int main(){
 for(b=0;b<=8;b++){
  for(auto &x:ex_score)x.fill(-999);
  E.clear();adj.fill(0);cores=0;
  for(int i=0;i<b;i++)for(int j=i+1;j<b;j++)E.push_back({i,j});
  scan(0,0);
  std::cout<<"b "<<b<<" cores "<<cores<<std::endl;
  for(int a=2;a<=10-b;a++)for(int n=0;n<=1;n++){
   int r=a+b+n;
   if(r>=9&&r<=10)std::cout<<"r "<<r<<" a "<<a<<" b "<<b<<" nucleus "<<n<<" score "<<ex_score[a][n]<<std::endl;
  }
 }
}
