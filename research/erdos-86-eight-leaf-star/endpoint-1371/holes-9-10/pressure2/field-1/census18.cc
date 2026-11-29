#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
#include <omp.h>
using namespace std;
using W=array<uint8_t,19>;
using U8=uint8_t;
constexpr U8 D1=2,D2=4,D3=8,D4=16,DH=32,M=D2|D4;
U8 par[256],adj[256][8];
bool OK[6][9][9][9][9];
void need(bool b){if(!b)throw runtime_error("invalid census input or invariant");}
void tables(bool reference){
 for(int x=0;x<256;++x){par[x]=popcount(unsigned(x))%2;for(int j=0;j<8;++j)adj[x][j]=x^(1<<j);}
 // t=5 serves as the hole sentinel; actual field and weighted RHS 0.
 for(int t: {1,2,3,4,5})for(int a=0;a<=8;++a)for(int b=0;b+a<=8;++b)for(int c=0;c+b+a<=8;++c)for(int d=0;d+c+b+a<=8;++d){
  const int target=t==5?0:t, weight=t==5?0:8;
  if(reference){
   // Independently enumerate all signs on the occupied neighbors,
   // not the affine completion of signed type counts.
   int n=0,types[8];
   for(int j=1;j<=4;++j)for(int k=0;k<array<int,4>{a,b,c,d}[j-1];++k)types[n++]=j;
   for(int m=0;m<(1<<n);++m){
    int S=0,U=0;
    for(int j=0;j<n;++j){int sg=(m>>j&1)?1:-1;S+=sg;U+=sg*types[j];}
    if(S==target&&U==weight){OK[t][a][b][c][d]=true;break;}
   }
   continue;
  }
  for(int v=-a;v<=a;v+=2)for(int w=-d;w<=d;w+=2){
   int r=weight-2*target+v-2*w;
   int q=target-v-w-r;
   if(abs(r)<=c&&abs(q)<=b&&(r+c)%2==0&&(q+b)%2==0)OK[t][a][b][c][d]=true;
  }
 }
}
vector<W> extensions(istream& f,array<int,19>& parity_hist){
 int n,len,k;f>>n>>len;need(n==17547&&len==8);
 set<W> ext;
 for(int i=0;i<n;++i){
  f>>k;need(k==18);
  array<int,18> u{};
  int n_even=0;
  for(int j=0;j<18;++j){
   f>>u[j];need(f&&u[j]>=0&&u[j]<256);
   n_even+=1-par[u[j]];
   for(int v=0;v<j;++v)need(popcount(unsigned(u[j]^u[v]))>=3);
  }
  ++parity_hist[n_even];
  if(n_even!=9)continue;
  for(int o=0;o<2;++o){
   array<int,256> pair_degree{};
   array<bool,256> forbid{};
   for(int aa:u){
    int a=aa^o;
    if(par[a]){
     forbid[a]=true;
     for(int j=0;j<8;++j)for(int k=j+1;k<8;++k)++pair_degree[a^(1<<j)^(1<<k)];
    }else{
     for(int b:adj[a])forbid[b]=true;
    }
   }
   for(int x=1;x<256;++x)if(par[x]&&!forbid[x]&&pair_degree[x]==1){
    W z;for(int j=0;j<18;++j)z[j]=u[j]^o;z[18]=x;sort(z.begin(),z.end());ext.insert(z);
   }
  }
 }
 int extra;need(!(f>>extra));
 return vector<W>(ext.begin(),ext.end());
}
struct Data {
 bool h[256]{};
 U8 q[256]{};
 int a=-1,b=-1;
 explicit Data(const W&W1){
  for(int x:W1){h[x]=true;for(int y:adj[x])++q[y];}
  for(int x:W1)if(par[x])for(int y:W1)if(x<y&&par[y]&&popcount(unsigned(x^y))==2){need(a<0);a=x;b=y;}
  need(a>=0);
 }
};
// Generic GAC at each site except where all choices already singleton.
// Return false only after an impossible local signed count or an exact
// field-4 counting contradiction. Domain reductions never assume the gauge
// signs used in the subsequent CNF passes.
bool possible(const Data&D,int anomaly){
 array<U8,256> T;
 for(int x=0;x<256;++x)T[x]=D.h[x]?DH:x==anomaly?D1:D.q[x]%2?D3:M;
 int changed;
 do{
  changed=0;
  for(int x=0;x<256;++x){
   int n[6]={}, k=0, mb[8];
   for(int y:adj[x]){
    int d=T[y];
    if(d==M)mb[k++]=y;
    else ++n[countr_zero(unsigned(d))];
   }
   unsigned self=0;
   int lo=k+1,hi=-1;
   for(int t: {1,2,3,4,5})if(T[x]&(1<<t)){
    for(int j=0;j<=k;++j)if(OK[t][n[1]][n[2]+k-j][n[3]][n[4]+j]){
     self|=1<<t;lo=min(lo,j);hi=max(hi,j);
    }
   }
   if(!self)return false;
   if(T[x]!=self){T[x]=self;++changed;}
   if(k&&(!hi||lo==k))for(int j=0;j<k;++j){
    T[mb[j]]=hi?D4:D2;++changed;
   }
  }
  int have[2]={}, free[2]={};
  for(int x=0;x<256;++x){have[par[x]]+=T[x]==D4;free[par[x]]+=T[x]==M;}
  for(int s=0;s<2;++s){
   int rem=(s?10:8)-have[s];
   if(rem<0||rem>free[s])return false;
   if(free[s]&&(rem==0||rem==free[s]))
    for(int x=0;x<256;++x)if(par[x]==s&&T[x]==M)T[x]=rem?D4:D2,++changed;
  }
 }while(changed);
 return true;
}
int main(int argc,char**argv){
 need(argc==2 || argc==3);
 const bool raw=argc==3 && string(argv[2])=="--raw";
 const bool reference=argc==3 && string(argv[2])=="--reference-table";
 need(argc==2||raw||reference);
 tables(reference);
 ifstream f(argv[1]);need(bool(f));
 array<int,19> hist{};
 auto supports=extensions(f,hist);
 for(int j=0;j<19;++j)if(hist[j])cerr<<"parity "<<j<<" "<<hist[j]<<'\n';
 cerr<<"unique oriented pressure-2 extensions "<<supports.size()<<'\n';
 if(raw){
  for(auto &z:supports) for(int x:z)cout.put(char(x));
  return 0;
 }
 vector<vector<int>> results(supports.size());
 #pragma omp parallel for schedule(dynamic,64)
 for(size_t i=0;i<supports.size();++i){
   const Data D(supports[i]);
   for(int y:{D.a,D.b})for(int x:adj[y])if(D.q[x]==1&&possible(D,x))results[i].push_back(x);
 }
 size_t remaining=0, pairs=0;
 for(size_t i=0;i<supports.size();++i)if(!results[i].empty()){
   ++remaining;pairs+=results[i].size();
   for(int x:supports[i])cout<<x<<' ';
   cout<<':';for(int x:results[i])cout<<' '<<x;cout<<'\n';
 }
 cerr<<"unresolved supports "<<remaining<<" unresolved support/field1 pairs "<<pairs<<'\n';
}
