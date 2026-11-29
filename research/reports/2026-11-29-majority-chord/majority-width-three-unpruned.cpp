#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
array<unsigned,9>P{};
uint64_t through[10]{}, strict[10]{}, bad[10]{};
void analyze(int n){
  const unsigned U=(1u<<n)-1;
  unsigned L[512]{},R[512]{}, C[9][9]{};
  L[0]=R[U]=1;
  for(unsigned s=0;s<U;++s)if(L[s])for(int v=0;v<n;++v){
    unsigned b=1u<<v;if(!(s&b) && !(P[v]&~s))L[s|b]+=L[s];
  }
  for(int s=int(U)-1;s>=0;--s)if(L[s])for(int v=0;v<n;++v){
    unsigned b=1u<<v;if(!(s&b) && !(P[v]&~s))R[s]+=R[s|b];
  }
  assert(L[U]==R[0]);
  for(unsigned s=1;s<=U;++s)if(L[s])for(int v=0;v<n;++v){
    unsigned b=1u<<v; if((s&b) && !(P[v]&~s) && L[s^b])
      for(int u=0;u<n;++u)if(u!=v && (s&(1u<<u)))C[u][v]+=L[s^b]*R[s];
  }
  unsigned incoming[9]{}; int order[9];
  for(int u=0;u<n;++u)for(int v=u+1;v<n;++v){
    assert(C[u][v]+C[v][u]==L[U]); if(C[u][v]==C[v][u])return;
    incoming[C[u][v]>C[v][u]?v:u]|=1u<<(C[u][v]>C[v][u]?u:v);
  }
  unsigned remaining=U;
  for(int j=0;j<n;++j){int v=0;while(v<n && (!(remaining&(1u<<v)) || (incoming[v]&remaining)))++v;
    if(v==n)return;order[j]=v;remaining^=1u<<v;
  }
  ++strict[n];
  unsigned all=0,adj=0;
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
    unsigned q=C[order[j]][order[i]];all=max(all,q);if(j==i+1)adj=max(adj,q);
  }
  if(all>adj)++bad[n];
}
void grow(int n,bool width3){
  ++through[n];
  if(width3)analyze(n);
  if(n==9)return;
  unsigned U=(1u<<n)-1, forbidden[84]{}, pairs[36]{}; int nf=0,np=0;
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)if(!(P[b]&(1u<<a))){
    unsigned ab=(1u<<a)|(1u<<b); pairs[np++]=ab;
    for(int c=b+1;c<n;++c)if(!(P[c]&ab))forbidden[nf++]=ab|(1u<<c);
  }
  for(unsigned d=0;d<=U;++d){
    if(d){
      bool ok=true;for(unsigned w=d;w;w&=w-1) if(P[__builtin_ctz(w)]&~d){ok=false;break;}
      if(!ok)continue;
    }
    bool w4=false;for(int i=0;i<nf;++i)if(!(forbidden[i]&d)){w4=true;break;}if(w4)continue;
    bool w3=width3;for(int i=0;!w3&&i<np;++i)w3=!(pairs[i]&d);
    P[n]=d;grow(n+1,w3);
  }
}
int main(){grow(0,false);for(int n=0;n<10;++n)cout<<n<<" "<<through[n]<<" "<<strict[n]<<" "<<bad[n]<<"\n";}
