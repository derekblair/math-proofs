#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using V=vector<int>;
int bit(int x){return __builtin_ctz(x);}
V join(const V&A,const V&B){
 V C=A;int n=A.size();
 auto lift=[&](int x){return (x&3)|((x&~3)<<(n-2));};
 C[0]|=lift(B[0]);C[1]|=lift(B[1]);
 for(int i=2;i<(int)B.size();i++)C.push_back(lift(B[i]));
 return C;
}
array<int,100> fibres(const V&D){
 const int n=D.size(),N=1<<n,O=N-4;
 int req[1024]={},le[1024]={1};bool ideal[1024]={true};
 for(int x=1;x<N;x++){
  int b=x&-x;req[x]=req[x-b]|D[bit(b)];ideal[x]=!(req[x]&~x);
  for(int z=x;z;z&=z-1){int v=bit(z);if(!(D[v]&x))le[x]+=le[x^(1<<v)];}
 }
 array<int,100> R{};
 for(int a=0;a<2;a++){
  int b=1-a;
  if(D[a]>>b&1)continue;
  for(int X=O;;X=(X-1)&O){
   if(ideal[X]&&!(D[a]&~X)){
    int left=O^X,A=X|(1<<a);
    for(int Y=left;;Y=(Y-1)&left){
     int Z=A|Y;
     if(ideal[Z]&&!(D[b]&~Z)){
      int p=__builtin_popcount(X),q=__builtin_popcount(X|Y)+1;
      int idx=a?10*q+p:10*p+q;
      R[idx]+=le[X]*le[Y]*le[left^Y];
     }
     if(!Y)break;
    }
   }
   if(!X)break;
  }
 }
 return R;
}
pair<int,int> signature(const V&D,int x,bool rev){
 int a=0,b=3;
 for(int v=0;v<2;v++){
  int r=rev?2-v:v+1;
  if(D[x]>>v&1)a=max(a,r);
  if(D[v]>>x&1)b=min(b,r);
 }
 return {a,b};
}
bool robust(const V&D,bool ordered,int &queries){
 const int n=D.size();
 vector<pair<int,int>> Q;
 for(int x=2;x<n;x++)for(int y=x+1;y<n;y++){
  if ((D[x]>>y&1)||(D[y]>>x&1)) continue;
  if(signature(D,x,false)!=signature(D,y,false))continue;

  Q.push_back({x,y});
 }
 if(Q.empty())return false;
 auto d=fibres(D);assert(accumulate(d.begin(),d.end(),0)>0);
 for(auto [x,y]:Q){
  queries++;
  auto A=D;A[y]|=1<<x;
  auto e=fibres(A);
  if(ordered){
   bool yes=true;
   for(int k=0;k<100;k++)if(d[k]>3*e[k]||3*e[k]>2*d[k]){yes=false;break;}
   if(yes)return true;
  } else {
   int L[2][2]={{1,1},{1,1}},U[2][2]={{0,1},{0,1}};
   for(int k=0;k<100;k++)if(d[k]){
    int o=k/10<k%10?0:1;
    if(int64_t(e[k])*L[o][1]<int64_t(d[k])*L[o][0]){L[o][0]=e[k];L[o][1]=d[k];}
    if(int64_t(e[k])*U[o][1]>int64_t(d[k])*U[o][0]){U[o][0]=e[k];U[o][1]=d[k];}
   }
   if(3*L[0][0]>=L[0][1]&&3*U[0][0]<=2*U[0][1]
     && 2LL*L[0][0]*L[1][1]+1LL*L[1][0]*L[0][1]>=1LL*L[0][1]*L[1][1]
     && 2LL*U[0][0]*U[1][1]+1LL*U[1][0]*U[0][1]<=2LL*U[0][1]*U[1][1]) return true;
  }
 }
 return false;
}
int main(int argc,char**argv){
 int e=argc>1?atoi(argv[1]):0;
 string root="";ifstream in(root+"edgebase"+to_string(e)+".txt");
 ofstream out(root+"edgemajority"+to_string(e)+".txt");
 int n,m;in>>n>>m;vector<V>T(n);
 for(int i=0;i<n;i++){int k;in>>k;T[i].resize(k);for(int &v:T[i])in>>v;}
 vector<vector<int>> G(n);int cut=0,queries=0,single=0;
 vector<bool> alive(n,true);
 for(int i=0;i<n;i++)if(robust(T[i],e,queries)){alive[i]=false;single++;}
 out<<n<<" "<<single<<"\n";
 for(int i=0;i<n;i++)out<<alive[i]<<" ";
 out<<"\n";
 for(int k=0;k<m;k++){
  int i,j;in>>i>>j;assert(i<j);
  if(!alive[i]||!alive[j]){cut++;continue;}
  auto P=join(T[i],T[j]); // Q relation shared, outside relations must close.
  for(int a=0;a<(int)P.size();a++)for(int b=0;b<(int)P.size();b++)if(P[b]>>a&1)P[b]|=P[a];
  if(robust(P,e,queries))cut++;
  else G[i].push_back(j);
 }
 cout<<e<<" "<<n<<" single "<<single<<" edges "<<m<<" fibre pruned "<<cut<<" left "<<m-cut<<" queries "<<queries<<endl;
 for(int i=0;i<n;i++){
  for(int j:G[i])out<<i<<" "<<j<<"\n";
 }
}
