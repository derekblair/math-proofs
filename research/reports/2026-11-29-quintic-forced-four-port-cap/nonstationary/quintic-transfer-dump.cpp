#include <bits/stdc++.h>
using namespace std;
struct State{int mask;array<pair<int,int>,2> pairs;};
vector<State> S;
struct DS{int A[18];DS(){iota(A,A+18,0);}int get(int x){return A[x]==x?x:A[x]=get(A[x]);}
 bool join(int x,int y){x=get(x);y=get(y);if(x==y)return false;A[x]=y;return true;}};
vector<pair<int,int>> arcs;
array<vector<int>,32> at;
array<int,5> LP,RP,perm;
int n;
// raw[(p incoming), (q physical outgoing)] counts up to two; permute outgoing later.
using Mat=array<array<unsigned char,25>,25>;
Mat make(const vector<pair<int,int>>& E){
 Mat T{};
 int m=E.size();
 for(int k=0;k<(1<<m);k++){
  DS d; int D[16]={};
  bool ok=true;
  for(int t=k;t;t&=t-1){auto [x,y]=E[__builtin_ctz(t)];if(++D[x]>2||++D[y]>2||!d.join(x,y)){ok=false;break;}}
  if(!ok)continue;
  for(int p=0;p<32;p++)if(!at[p].empty()){
   int r=0,ee[16];copy(D,D+n,ee);bool fit=true;
   for(int i=0;i<5;i++)if(p>>i&1)if(++ee[LP[i]]>2){fit=false;break;}
   if(!fit)continue;
   for(int i=0;i<5;i++)if(ee[RP[i]]==1){ee[RP[i]]++;r|=1<<i;}
   for(int i=0;i<n;i++)if(ee[i]!=2){fit=false;break;}
   if(!fit||at[r].empty())continue;
   for(int i:at[p]){
    DS v=d;fit=true;
    for(auto [a,b]:S[i].pairs)if(a>=0&&!v.join(LP[a],LP[b])){fit=false;break;}
    if(!fit)continue;
    for(int j:at[r]){
     bool all=true;
     for(auto [a,b]:S[j].pairs)if(a>=0&&v.get(RP[a])!=v.get(RP[b])){all=false;break;}
     if(all){auto &x=T[i][j];if(x<2)++x;}
    }
   }
  }
 }
 return T;
}
int check(const Mat& X,array<int,5> map){
 int Q[25];
 for(int i=0;i<25;i++){
  int z=0;vector<pair<int,int>> out;
  for(auto [a,b]:S[i].pairs)if(a>=0){a=map[a];b=map[b];z|=(1<<a)|(1<<b);if(a>b)swap(a,b);out.emplace_back(a,b);}
  sort(out.begin(),out.end()); Q[i]=-1;
  for(int j:at[z]){
   bool same=true;for(int x=0;x<(int)out.size();x++)if(S[j].pairs[x]!=out[x])same=false;
   if(same){Q[i]=j;break;}
  }
  if(Q[i]<0)abort();
 }
 Mat T{}; vector<int> fw(25),bw(25);
 for(int i=0;i<25;i++)for(int j=0;j<25;j++)if(X[i][j])T[i][Q[j]]=X[i][j];
 for(int i=10;i<25;i++)fw[i]=bw[i]=1;
 for(int t=0;t<25;t++)for(int i=0;i<25;i++)for(int j=0;j<25;j++)if(T[i][j]){if(fw[i])fw[j]=1;if(bw[j])bw[i]=1;}
 unsigned R[25]={};
 for(int i=0;i<25;i++)if(fw[i]&&bw[i])for(int j=0;j<25;j++)if(fw[j]&&bw[j]&&T[i][j])R[i]|=1<<j;
 for(int k=0;k<25;k++)for(int i=0;i<25;i++)if(R[i]>>k&1)R[i]|=R[k];
 bool primitive=false;
 for(int i=0;i<25;i++)if(R[i]>>i&1){
  int D[25];fill(D,D+25,-1);D[i]=0;vector<int> Q0{ i };bool branching=false;int period=0;
  for(int q=0;q<(int)Q0.size();q++){int u=Q0[q], degree=0;
   for(int v=0;v<25;v++)if(T[u][v]&&(R[v]>>i&1)){
    if(D[v]<0){D[v]=D[u]+1;Q0.push_back(v);}
    period=gcd(period,abs(D[u]+1-D[v]));degree+=T[u][v];
   }
   branching|=degree>1;
  }
  primitive|=branching&&period==1;
 }
 if(primitive)return 3;
 bool cyc=false;
 for(int i=0;i<25;i++)if(R[i]>>i&1){
  cyc=true; int total=0;
  for(int j=0;j<25;j++)if(R[j]>>j&1){
    if((R[i]>>j&1)&&!(R[j]>>i&1))return 2;
    if(R[j]>>i&1)total+=T[i][j];
  }
  if(total!=1)return 2;
 }
 return cyc?1:0;
}
int main(int argc,char**argv){
 n=argc>1?atoi(argv[1]):6;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)S.push_back({(1<<a)|(1<<b),{{{a,b},{-1,-1}}}});
 for(int m=0;m<5;m++){
  int v[4],c=0;for(int i=0;i<5;i++)if(i!=m)v[c++]=i;
  for(int i=1;i<4;i++){vector<int>w;for(int j=1;j<4;j++)if(j!=i)w.push_back(v[j]);
    S.push_back({31^(1<<m),{{{v[0],v[i]},{w[0],w[1]}}}});}
 }
 for(int i=0;i<25;i++)at[S[i].mask].push_back(i);
 int m; cin>>m;
 for(int&v:LP)cin>>v;for(int&v:RP)cin>>v;
 vector<pair<int,int>> E(m);for(auto &[a,b]:E)cin>>a>>b;
 auto T=make(E);
 for(auto r:T){for(auto e:r)cout<<int(e)<<" ";cout<<endl;}
}
