#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
#ifndef CYCLE_LENGTH
#define CYCLE_LENGTH 6
#endif
constexpr int K=CYCLE_LENGTH,D=4096;
int TARGET; uint64_t nodes=0,leaves=0,prunes=0; int maxdepth=0;
int W(int a,int b,int c){ if(a<b)swap(a,b); if(b<c)swap(b,c); if(a<b)swap(a,b);
 if(c*(a+b)<=a*b)return a+b; int64_t s=int64_t(a)*b+int64_t(a)*c+int64_t(b)*c, t=4LL*a*b*c; return (s*s+t-1)/t; }
int bound(const array<int,K>& l,const array<int,K>& h){
 int res=2*D-*max_element(l.begin(),l.end()); if(res<=TARGET)return res;
 int P[K][K];int T[K][K][K];
 for(int i=0;i<K;i++)P[i][1]=D;
 for(int j=2;j<K;j++)for(int i=0;i<K;i++){int e=(i+j)%K;
 int s=min(P[i][j-1]+h[(e+K-1)%K],P[(i+1)%K][j-1]+h[(i+1)%K]);
 for(int k=1;k<j;k++){int f=(i+k)%K;if(P[i][k]>=s||P[f][j-k]>=s)continue;s=min(s,max({P[i][k],P[f][j-k],W(D-l[i],D-l[f],D-l[e])}));}P[i][j]=s;
 }
 for(int i=0;i<K;i++)for(int j=1;j<K;j++)res=min(res,max(P[i][j],P[(i+j)%K][K-j]));
 return res;
}
bool verify(array<int,K> l,array<int,K> h,int depth){
 nodes++;maxdepth=max(depth,maxdepth);
 for(int i=1;i<K;i++){h[0]=min(h[0],h[i]);l[i]=max(l[i],l[0]);}
 h[1]=min(h[1],h[K-1]);l[K-1]=max(l[K-1],l[1]);
 for(int i=0;i<K;i++)if(h[i]<l[i]){prunes++;return true;}
 if(bound(l,h)<=TARGET){leaves++;return true;}
 int b=0;for(int i=1;i<K;i++)if(h[i]-l[i]>h[b]-l[b])b=i;
 if(h[b]-l[b]<=1){cout<<"UNCOVERED "<<bound(l,h)<<" target "<<TARGET<<" nodes "<<nodes<<" depth "<<depth<<"\n";for(int i=0;i<K;i++)cout<<l[i]<<":"<<h[i]<<" ";cout<<"\n";return false;}
 int t=(h[b]+l[b])/2; auto H=h,L=l;H[b]=t;L[b]=t;
 return verify(l,H,depth+1)&&verify(L,h,depth+1);
}
int main(int argc,char**argv){TARGET=atoi(argv[1]);array<int,K> l{},h;h.fill(D);
 bool ok=verify(l,h,0);cout<<ok<<" "<<TARGET<<"/"<<D<<" nodes "<<nodes<<" leaves "<<leaves<<" prunes "<<prunes<<" depth "<<maxdepth<<"\n";return !ok;}
