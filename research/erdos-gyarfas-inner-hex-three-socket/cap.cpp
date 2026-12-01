#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <set>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using M=uint64_t;
using Row=array<M,64>;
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
 int n=argc>1?atoi(argv[1]):14, mode=argc>2?atoi(argv[2]):0, c4=argc>3?atoi(argv[3]):0;
 int m,a,b,c;
 while(cin>>m>>a>>b>>c) {
  if(m>n)continue;
  Row g{};auto link=[&](int a,int b){g[a]|=1ull<<b;g[b]|=1ull<<a;};
  auto unlink=[&](int a,int b){g[a]&=~(1ull<<b);g[b]&=~(1ull<<a);};
  for(int i=0;i<15;i++)link(i,(i+1)%15);
  link(1,15);link(15,16);link(16,17);link(17,3);
  int last=0,Q=18;for(int j=1;j<6-mode;j++){link(last,Q);last=Q++;}
  link(last,4+mode);
  int N=Q+n;
  vector<int> p={0,a,a+b},o={15,16,17};
  vector<int> deg(n,3);
  for(int i=0;i<m;i++){link(Q+i,Q+(i+1)%m);deg[i]-=2;}
  for(int i=0;i<3;i++){link(o[i],Q+p[i]);--deg[p[i]];}
  if(witness(g,N)||chord(g)){cout<<"BASE_BAD "<<m<<" "<<a<<b<<c<<"\n";continue;}
  struct R{int x,y;};
  vector<R> chords;
  long long visits=0,leaves=0,unpruned=0,cycpr=0,sectorpr=0;
  auto checkEdge=[&](int x,int y)->bool{
   auto paths=[&](auto&& f,int v,M used,int j)->bool{
    if((j==3||j==7)&&(g[v]&(1ull<<y)))return true;
    if(j==7)return false;
    M Z=g[v]&~used;
    while(Z){int w=__builtin_ctzll(Z);Z&=Z-1;if(f(f,w,used|(1ull<<w),j+1))return true;}
    return false;
   };
   return !paths(paths,x,(1ull<<x)|(1ull<<y),1);
  };
  auto extend=[&](auto&& self,int x)->void{
   visits++;
   while(x<n&&deg[x]==0)x++;
   if(x>=m&&x<n&&deg[x]==3){return;}
   if(x==n){
    leaves++;
    // Connectedness of H; the boundary is already connected.
    M seen=((1ull<<m)-1)<<Q,Z=seen;
    while(Z){int w=__builtin_ctzll(Z);Z&=Z-1;M A=g[w]&~((1ull<<Q)-1)&~seen;
     seen|=A;Z|=A;}
    if(__builtin_popcountll(seen)!=n)return;
    if(chord(g)||witness(g,N))return;
    unpruned++;
    cout<<"SURVIVOR edges";for(int u=Q;u<N;u++)for(int v=u+1;v<N;v++)if(g[u]>>v&1) cout<<" "<<u-Q<<"-"<<v-Q;cout<<"\n";
    return;
   }
   auto pick=[&](auto&& pick,int next,int left)->void{
    if(!left){int dx=deg[x];deg[x]=0;self(self,x+1);deg[x]=dx;return;}
    for(int y=next;y<n;y++)if(deg[y]>0 && !(g[Q+x]>> (Q+y)&1)){
     if(y>m&&deg[y]==3&&deg[y-1]==3)break;
     bool edgeChord=y<m;
     if(edgeChord){
      int ports=count_if(p.begin(),p.end(),[&](int z){return x<z&&z<y;});
      if(ports==0||ports==3
         ||(c4&&((ports==1&&y-x!=2)||(ports==2&&m-y+x!=2)))){
       sectorpr++;continue;
      }
      bool bad=false;
      for(auto [s,t]:chords)if((x<s&&s<y)!=(x<t&&t<y)){bad=true;break;}
      if(bad){sectorpr++;continue;}
     }
     if(!checkEdge(Q+x,Q+y)){cycpr++;continue;}
     link(Q+x,Q+y);--deg[y];
     if(edgeChord)chords.push_back({x,y});
     pick(pick,y+1,left-1);
     if(edgeChord)chords.pop_back();
     ++deg[y];unlink(Q+x,Q+y);
    }
   };
   pick(pick,x+1,deg[x]);
  };
  extend(extend,0);
  cout<<"row "<<n<<" "<<mode<<" "<<c4<<" "<<m<<" "<<a<<" "<<b<<" "<<c<<" visits/leaves/surv/short/sector "
   <<visits<<" "<<leaves<<" "<<unpruned<<" "<<cycpr<<" "<<sectorpr<<"\n"<<flush;
 }
}
