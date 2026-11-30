#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using R=array<int,7>;using C=array<int,9>;
int full(C const& h){int k=0,m=0;int piv[8]={};for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)if(i!=0||j!=1){
 int a=((h[k]<<(2*i))^(h[k]<<(2*j)))&255;k++;
 for(int b=7;b>=0;--b) if(a>>b&1){if(piv[b])a^=piv[b];else{piv[b]=a;++m;break;}}
 }return m==8;}
bool good(R q,C tag){
 C h{};
 for(int i=0;i<5;++i)h[tag[4+i]]=q[i+1];
 int x=q[0],y=q[6];
 for(int a=1;a<=3;++a)if(a!=x)for(int b=1;b<=3;++b)if(b!=y){
  h[tag[0]]=a;h[tag[1]]=a^x;h[tag[2]]=b;h[tag[3]]=b^y;
  if(full(h))return true;
 }
 return false;
}
int encode(R q){int z=0;for(int x:q)z=z*3+x-1;return z;}
vector<R> hues[64];
void walks(int mask,int d,int h,R q){
 if(d==6){q[6]=h;hues[mask].push_back(q);return;}
 for(int a=1;a<=3;++a)if((a!=h)==bool(mask>>d&1)){
  if(d==5){walks(mask,d+1,a,q);}
  else for(int r=1;r<=3;++r)if(r!=a){
    q[d+1]=a^r;walks(mask,d+1,r,q);
  }
 }
}
int main(int argc,char**argv){
 int threshold=atoi(argv[1]);
 for(int m=0;m<64;m++)walks(m,0,1,{1,0,0,0,0,0,0});
 C tag{};int p=0;
 array<unsigned long long,7> counts{};int maxglob=0;
 while(cin>>tag[0]>>tag[1]>>tag[2]>>tag[3]){
  int n=4;for(int i=0;i<9;++i)if(find(tag.begin(),tag.begin()+4,i)==tag.begin()+4)tag[n++]=i;
  do{
   array<int,2187> rk;rk.fill(-1);
   for(int at=1;at<=5;++at){
   vector<int> cnt(128);
   for(int m=0;m<64;++m){
    int bad0=0,bad1=0;
    for(auto w:hues[m]){
      int u=w[at],v=encode(w);if(rk[v]<0)rk[v]=!good(w,tag);bad0+=rk[v];
      for(int h=1;h<=3;++h)if(h!=u){
       w[at]=h;v=encode(w);if(rk[v]<0)rk[v]=!good(w,tag);bad1+=rk[v];
      }
    }
    cnt[m]=bad0*(65536/hues[m].size());
    cnt[m+64]=bad1*(32768/hues[m].size());
    maxglob=max({maxglob,cnt[m],cnt[m+64]});
   }
   vector<int> local;
   auto rec=[&](auto self,vector<int> const& A,int d,int h,int st)->void{
    if(*max_element(A.begin(),A.end())<(threshold<<(2*h)))return;
    if(A.size()==1){local.push_back(st);return;}
    vector<int>X(A.size()/2),Y(X),Q(X),W(X);
    for(int i=0;i<(int)X.size();++i){X[i]=A[2*i];Y[i]=A[2*i+1];Q[i]=X[i]+3*Y[i];W[i]=2*(X[i]+Y[i]);}
    if(d<6)self(self,X,d+1,h,st);self(self,Y,d+1,h,st|(1<<(2*d)));
    self(self,Q,d+1,h+1,st|(2<<(2*d)));self(self,W,d+1,h+1,st|(2<<(2*d)));
   };
   rec(rec,cnt,0,0,0);sort(local.begin(),local.end());local.erase(unique(local.begin(),local.end()),local.end());
   for(int s:local){
    int h=0;for(int i=0;i<7;++i)h+=((s>>(2*i)&3)==2);++counts[h];
    for(int v:tag)cout<<v<<' ';cout<<at<<' '<<s<<'\n';
   }
   }
  }while(next_permutation(tag.begin()+4,tag.end()));
  cerr<<"processed orbit "<<++p<<", rank-bad max "<<maxglob<<'\n';
 }
 for(int i=0;i<7;++i)cerr<<i<<' '<<counts[i]<<'\n';
}
