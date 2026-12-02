#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using M=uint64_t;
using Row=array<M,40>;
bool witness(const Row &g,int N){
 auto rec=[&](auto&&f,int root,int a,M seen,int k)->bool{
  if((k==4||k==8||k==16||k==32)&&(g[a]&(1ull<<root)))return true;
  if(k==32)return false;
  M X=g[a]&~seen&(~0ull<<(root+1));
  while(X){int b=__builtin_ctzll(X);X&=X-1;if(f(f,root,b,seen|(1ull<<b),k+1))return true;}
  return false;
 };
 for(int a=0;a<N;a++)if(rec(rec,a,a,1ull<<a,1))return true;
 return false;
}
bool chord(const Row &g){
 int ok[]={0,0,0,8,6,38,90,188};
 auto rec=[&](auto&&f,int a,int b,M seen,int k)->bool{
  M X=g[b]&~seen;
  while(X){int c=__builtin_ctzll(X);X&=X-1;
   if(c<15){
    if(c<=a)continue;
    int d=min(c-a,15-(c-a));
    if(k==1&&d==1)continue;
    if(!(ok[k]>>d&1))return true;
   } else if(k<7&&f(f,a,c,seen|(1ull<<c),k+1))return true;
  }
  return false;
 };
 for(int i=0;i<15;i++)if(rec(rec,i,i,1ull<<i,1))return true;
 return false;
}
int main(int argc,char**argv){
 int low=argc>1?atoi(argv[1]):1, high=argc>2?atoi(argv[2]):12;
 // Rim A0, A1, A2, A3,...; interior boundary detour 1-15-16-17-3.
 for(int mode:{0,1})for(int k:{3,4})for(int n=low;n<=high;n++){
  if((3*n-k)%2)continue;
  vector<int> out={15,16,17};if(k==4)out.push_back(2);
  vector<vector<int>> maps;
  vector<int> v(k);iota(v.begin(),v.end(),0);maps.push_back(v);
  // A coalescence involving q=16 only is possible with four ports. At most one.
  if(k==4)for(int m:{0,2,3}){auto w=v;w[m]=1;vector<int> p;for(int &x:w){auto it=find(p.begin(),p.end(),x);if(it==p.end()){p.push_back(x);x=p.size()-1;}else x=it-p.begin();}maps.push_back(w);}
  long long graphs=0,live=0,nonpower=0,cur=0;
  for(const auto &A:maps){
   if(*max_element(A.begin(),A.end())>=n)continue;
   Row g{};auto link=[&](int a,int b){g[a]|=1ull<<b;g[b]|=1ull<<a;};
   for(int i=0;i<15;i++)link(i,(i+1)%15);
   link(1,15);link(15,16);link(16,17);link(17,3);
   int u=0,N=18;int jmax=mode==0?6:5;
   for(int i=1;i<jmax;i++){link(u,N);u=N++;}
   link(u,mode==0?4:5);
   int base=N;N+=n;
   vector<int> d(n,3);
   for(int i=0;i<k;i++){link(out[i],base+A[i]);d[A[i]]--;}
   auto rec=[&](auto&& search,int a)->void{
    while(a<n&&d[a]==0)a++;
    if(a==n){
     graphs++;
     M S=1ull<<base,Z=S;
     while(Z){int b=__builtin_ctzll(Z);Z&=Z-1;M v=g[b]&~((1ull<<base)-1)&~S;S|=v;Z|=v;}
     if(__builtin_popcountll(S)!=n)return;
     live++;
     if(!chord(g)&&!witness(g,N))nonpower++;
     return;
    }
    int x=base+a;
    auto pick=[&](auto&& pick,int j,int left)->void{
     if(left==0){int t=d[a];d[a]=0;search(search,a+1);d[a]=t;return;}
     for(int b=j;b<n;b++)if(d[b]>0){
      int y=base+b;
      bool bad=false;
      auto paths=[&](auto&& step,int v,M used,int j)->void{
       if(bad)return;
       if((j==3||j==7)&&(g[v]&(1ull<<y))){bad=true;return;}
       if(j==7)return;
       M next=g[v]&~used;
       while(next){int w=__builtin_ctzll(next);next&=next-1;step(step,w,used|(1ull<<w),j+1);}
      };
      // A new edge closes a 4/8-cycle iff an old simple path of length 3/7 joins its ends.
      // Here j counts vertices in the path from x to the last vertex before y.
      paths(paths,x,(1ull<<x)|(1ull<<y),1);
      if(bad){cur++;continue;}
      --d[b];link(x,y);
      pick(pick,b+1,left-1);
      g[x]&=~(1ull<<y);g[y]&=~(1ull<<x);++d[b];
     }
    };
    pick(pick,a+1,d[a]);
   };
   rec(rec,0);
  }
  cout<<mode<<" "<<k<<" "<<n<<" "<<graphs<<" "<<live<<" "<<nonpower<<" "<<cur<<"\n"<<flush;
 }
}
