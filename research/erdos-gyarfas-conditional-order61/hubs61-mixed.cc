#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using namespace std;
using M=uint64_t;
constexpr M bit(int a){return M(1)<<a;}
constexpr M mask(int n){return (M(1)<<n)-1;}
constexpr int NP=16;
array<M,52> G{};
array<int,NP> deg{};
array<int,24> rem{};
array<M,24> allowedLine{};
int t=0, ec=0, want=0, hc=0, lc=0, lineCount=0;
long long cap=5000000, mandated=0,nodes=0, bases=0, pNodes=0, pairsTested=0;
bool capped=false,found=false;
vector<pair<int,int>> E,pairs,mandate;
int group(int u){return u<3*t?u/3:-1;}
int degree(int u){return group(u)<0?3:(u%3==0?1:2);}
M distball(int u,int h){
 M r=bit(u),q=r;
 for(int j=0;j<h;++j){
  M a=0;for(M p=q;p;p&=p-1)a|=G[countr_zero(p)];
  q=a&~r;r|=q;if(!q)break;
 }
 return r;
}
void inc(int a,int b){G[a]|=bit(b);G[b]|=bit(a);}
void exc(int a,int b){G[a]^=bit(b);G[b]^=bit(a);}
void edge(int a,int b){
 int m=NP+ec++;inc(a,m);inc(b,m);++deg[a];++deg[b];E.emplace_back(a,b);
}
void undo(int a,int b){
 int m=NP+--ec;exc(a,m);exc(b,m);--deg[a];--deg[b];E.pop_back();
}
int line(int i){return i<want?NP+i:lc+i-want;}
bool finish(int d){
 if(++pNodes+nodes+mandated>cap){capped=true;return true;}
 if(d==12){found=true;return true;}
 M all=0;for(int i=0;i<lineCount;++i)if(rem[i])all|=bit(i);
 int a=-1,best=999;M picks=0;
 for(M q=all;q;q&=q-1){
  const int j=countr_zero(q);
  M c=allowedLine[j]&all,near=distball(line(j),6);
  for(M v=c;v;v&=v-1){int i=countr_zero(v);++pairsTested;if(near&bit(line(i)))c&=~bit(i);}
  const int s=popcount(c);
  if(s<rem[j])return false;
  if(s<best){best=s;a=j;picks=c;}
  if(best==1)break;
 }
 for(M p=picks;p;p&=p-1){
  int b=countr_zero(p),z=40+d;
  --rem[a];--rem[b];inc(z,line(a));inc(z,line(b));pairs.emplace_back(a,b);
  if(finish(d+1))return true;
  pairs.pop_back();exc(z,line(a));exc(z,line(b));++rem[a];++rem[b];
 }
 return false;
}
bool leaf(){
 if(ec!=want)throw logic_error("wrong ordinary edge count");
 ++bases;
 for(int i=0;i<lineCount;++i){
  rem[i]=i<want?1:2;
  const M n=distball(line(i),6);
  M c=0;for(int j=0;j<lineCount;++j)if(!(n&bit(line(j))))c|=bit(j);
  allowedLine[i]=c;
  if(popcount(c)<rem[i])return false;
 }
 return finish(0);
}
bool search();
bool fill(int u,M avail,int k){
 if(!k)return search();
 while(popcount(avail)>=k){
  const int v=countr_zero(avail);avail&=avail-1;
  bool earlier=false;
  if(v>=3*t&&!deg[v])for(int w=3*t;w<v;++w)if(w!=u&&!deg[w]){earlier=true;break;}
  if(earlier||deg[v]>=degree(v)||(distball(u,6)&bit(v)))continue;
  edge(u,v);if(fill(u,avail,k-1))return true;undo(u,v);
 }
 return false;
}
bool search(){
 if(++nodes+pNodes+mandated>cap){capped=true;return true;}
 M free=0;for(int u=0;u<NP;++u)if(deg[u]<degree(u))free|=bit(u);
 if(!free)return leaf();
 int a=-1,best=100000;M bestP=0;
 for(M o=free;o;o&=o-1){
  const int u=countr_zero(o),need=degree(u)-deg[u];
  M avail=free&~distball(u,6);
  if(group(u)>=0)avail&=~mask(3*t); // all mandated inter-hub edges are already present
  const int n=popcount(avail),v=need==1?n:need==2?n*(n-1)/2:n*(n-1)*(n-2)/6;
  if(n<need)return false;
  if(v<best){best=v;a=u;bestP=avail;}
 }
 return fill(a,bestP,degree(a)-deg[a]);
}
bool mandatory(int s){
 if(++mandated+pNodes+nodes>cap){capped=true;return true;}
 if(s==int(mandate.size()))return search();
 const auto [i,j]=mandate[s];
 for(int u=3*i;u<3*i+3;++u){
  if(deg[u]>=degree(u))continue;
  const M n=distball(u,6);
  for(int v=3*j;v<3*j+3;++v){
   if(deg[v]>=degree(v)||(n&bit(v)))continue;
   edge(u,v);if(mandatory(s+1))return true;undo(u,v);
  }
 }
 return false;
}
int main(int argc,char**argv){
 if(argc<2)return 2;
 t=stoi(argv[1]);if(t<1||t>4)return 2;
 if(argc>2)cap=stoll(argv[2]);
 want=24-2*t;hc=NP+want;lc=hc+t;lineCount=want+t;
 if(lc+t!=40)throw logic_error("line offsets");
 for(int i=0;i<t;++i){
  for(int j=0;j<3;++j)inc(3*i+j,hc+i);
  inc(3*i,lc+i);
  for(int j=i+1;j<t;++j)mandate.emplace_back(i,j);
 }
 if(t==1){
  // A=0, its sole ordinary neighbor=3, other two neighbors of 3=4,5.
  // Points 6..9 lie at ordinary H distance three from A and must be nonhub.
  edge(0,3);edge(3,4);edge(3,5);edge(4,6);edge(4,7);edge(5,8);edge(5,9);
 }else if(t==2&&argc>3){
  const int type=stoi(argv[3]);if(type<0||type>2)return 2;
  mandate.clear();
  if(type==0)edge(0,3);
  if(type==1)edge(0,4);
  if(type==2)edge(1,4);
 }
 mandatory(0);
 cout<<"hubs "<<t<<" mandatoryNodes "<<mandated<<" ordinaryNodes "<<nodes
     <<" ordinaryLeaves "<<bases<<" pairingNodes "<<pNodes<<" pairingChecks "<<pairsTested
     <<" capped "<<capped<<" witness "<<found<<'\n';
 if(found){
  for(int u=0;u<52;++u)for(int v=u+1;v<52;++v)if(G[u]&bit(v))cout<<u<<','<<v<<' ';
  cout<<'\n';
 }
 return capped?2:0;
}
