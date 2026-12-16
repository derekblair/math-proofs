#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using E=uint16_t;using St=array<uint8_t,7>;
int edge[6][6];
vector<pair<int,int>> all;
array<E,15> matched{};
E physicalNet(E w){E out=0;for(int i=0;i<15;i++)if(w>>i&1)out|=matched[i];return out;}
bool useful(int a,int b){
 array<int,6> g{0,1,2,3,4,5};
 for(int z:{a,b}){
  auto[i,j]=all[z];int x=g[i],y=g[j];for(auto &k:g)if(k==x)k=y;
 }
 return count(g.begin(),g.end(),g[0])>1&&g[4]!=g[5];
}
vector<E> nw,represent;
array<int,32768> lab{};
int top;
int comm[7][7];int single[6][6];
int type(E w){return lab[w];}
uint8_t join(uint8_t a,uint8_t b,int v=0){
 uint8_t out=0;
 for(int i=0;i<=top;i++)if(a>>i&1)for(int j=0;j<=top;j++)if(b>>j&1){
  int t=comm[comm[i][j]][v];if(t==top)return 1U<<top;
  out|=1U<<t;
 }
 return out;
}
uint8_t clean(uint8_t a){return a>>top&1?1U<<top:a;}
St fork(St const&a,St const&b){
 St r{};
 for(int x=0;x<6;x++){
  r[x]=clean(join(a[x],b[6])|join(b[x],a[6]));
  for(int y=0;y<6;y++)r[6]|=join(a[x],b[y],single[x][y]);
 }
 r[6]=clean(r[6]);return r;
}
bool C(St const&s){return s[6]>>top&1;}
bool O(St const&s){for(int i=0;i<6;i++)if(s[i]>>top&1)return true;return false;}
int support(St const&s){int f=0;for(int i=0;i<6;i++)if(s[i])f|=1<<i;return f;}
using P=array<int,6>;
vector<P> perms;vector<array<int,7>> maps;
struct R{St s;vector<St> orb;};
vector<R> N,B;set<St> ttN,ttB;
void push(vector<R>&a,set<St>&done,St f){
 if(done.contains(f))return;
 set<St> Q;
 for(int i=0;i<perms.size();i++){
  St y{};
  for(int k=0;k<7;k++)for(int t=0;t<=top;t++)if(f[k]>>t&1)y[k==6?6:perms[i][k]]|=1U<<maps[i][t];
  Q.insert(y);
 }
 for(auto y:Q)done.insert(y);
 a.push_back({*Q.begin(),{Q.begin(),Q.end()}});
}
int main(){
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  edge[j][i]=edge[i][j]=all.size();all.emplace_back(i,j);
 }
 for(int i=0;i<15;i++)for(int j=0;j<15;j++)if(i!=j&&useful(i,j))matched[i]|=1U<<j;
 lab.fill(-1);
 for(E w=0;w<32768;w++){
  E n=physicalNet(w);if(w&n)continue;
  auto at=find(nw.begin(),nw.end(),n);
  if(at==nw.end()){
   lab[w]=nw.size();nw.push_back(n);represent.push_back(w);
  }else lab[w]=at-nw.begin();
 }
 top=nw.size();assert(top==6&&represent[0]==0);
 unsigned verified=0;
 for(E w=0;w<32768;w++)if(lab[w]<0)lab[w]=top;
 for(int i=0;i<=top;i++)for(int j=0;j<=top;j++)
  comm[i][j]=(i==top||j==top)?top:type(represent[i]|represent[j]);
 for(E m=0;m<32768;m++)if(type(m)!=top)for(int j=0;j<top;j++){
  assert(type(m|represent[j])==comm[type(m)][j]);++verified;
 }
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)single[i][j]=i==j?0:type(1U<<edge[i][j]);
 P p{};iota(p.begin(),p.end(),0);do{
  if(p[0]!=0||p[4]<4||p[5]<4)continue;
  perms.push_back(p);array<int,7> m{};m[top]=top;
  for(int f=0;f<top;f++){
   E w=0;for(int i=0;i<15;i++)if(represent[f]>>i&1){auto[x,y]=all[i];w|=1U<<edge[p[x]][p[y]];}
   m[f]=type(w);
  }
  maps.push_back(m);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<6;i++){St x{};x[6]=x[i]=1;push(N,ttN,x);push(B,ttB,x);}
 uint64_t n=0;
 for(int i=0;i<N.size();i++){
  St a=N[i].s;
  for(int j=i;j>=0;j--)for(auto y:N[j].orb){
   if(++n>2000000){cout<<"INDEPENDENT UNKNOWN "<<N.size()<<" "<<B.size()<<endl;return 3;}
   auto z=fork(a,y);if(!O(z)){push(B,ttB,z);if(!C(z))push(N,ttN,z);}
  }
 }
 uint64_t t=0;
 for(int i=0;i<B.size();i++)for(int j=i;j>=0;j--)for(auto y:B[j].orb)
  if((support(y)|support(B[i].s))==63){
   assert(C(fork(B[i].s,y)));++t;
  }
 cout<<"Independent unpruned-tag exact closure "<<N.size()<<"/"<<ttN.size()<<" N, "<<B.size()<<"/"<<ttB.size()
     <<" O, "<<n<<" joins and "<<t<<" no-failure terminals; "<<verified<<" explicit neighborhood algebra checks"<<endl;
}
