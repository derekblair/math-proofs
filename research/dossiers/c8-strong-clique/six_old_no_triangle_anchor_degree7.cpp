#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using G=array<unsigned,28>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
bool add(G&A,int n,unsigned N){
 if(pc(N)>7)return false;
 for(unsigned q=N;q;q&=q-1)if(pc(A[lo(q)])>=7)return false;
 A[n]=N;
 for(unsigned q=N;q;q&=q-1)A[lo(q)]|=1u<<n;
 if(n<7)return true;
 auto dfs=[&](auto&&self,int y,unsigned R,int d)->bool{
  if(d==7)return A[y]>>n&1;
  for(unsigned q=R&A[y];q;q&=q-1)if(self(self,lo(q),R^(q&-q),d+1))return true;
  return false;
 };
 return !dfs(dfs,n,(1u<<n)-1,0);
}
int main(int argc,char**argv){
 int only=argc>1?atoi(argv[1]):-1;
 constexpr int nold=6;
 string w;set<tuple<unsigned,int,array<int,nold>>> keys;
 unsigned bit[nold][nold]{};
 int k=0;for(int x=0;x<nold;x++)for(int y=x+1;y<nold;y++)bit[x][y]=bit[y][x]=1u<<k++;
 while(cin>>w){
  if(w!="W"){getline(cin,w);continue;}
  int n,de,cap;unsigned m;cin>>n>>de>>cap>>m;
  assert(n==nold&&de==7&&m<(1u<<15));
  array<int,nold> t{};for(int &x:t)cin>>x;
  if(only>=0 && m!=unsigned(only))continue;
  if(any_of(t.begin(),t.end(),[](int x){return x>7;}))continue;
  array<int,nold> p{0,1,2,3,4,5};bool canon=true;
  do{
   unsigned M=0;
   for(int x=0;x<nold;x++)for(int y=x+1;y<nold;y++)if(m&bit[x][y])M|=bit[p[x]][p[y]];
   if(M!=m)continue;
   array<int,nold> T{};for(int x=0;x<nold;x++)T[p[x]]=t[x];
   if(T<t){canon=false;break;}
  }while(next_permutation(p.begin(),p.end()));
  if(canon)keys.insert({m,-cap,t});
 }
 int kept=0;
 for(auto [chart,b,t]:keys){
  array<int,nold>L{},d{},e{};
  array<int,nold> p{0,1,2,3,4,5},oldDegree{};
  for(int x=0;x<nold;x++)for(int y=0;y<nold;y++)if(chart&bit[x][y])oldDegree[x]++;
  sort(p.begin(),p.end(),[&](int x,int y){
   return make_pair(oldDegree[x]!=0,t[x])<make_pair(oldDegree[y]!=0,t[y]);
  });
  vector<pair<int,int>> E;unsigned bm[nold][nold]{};
  for(int x=0;x<nold;x++){
   d[x]=oldDegree[p[x]];L[x]=max(1,7-t[p[x]]);e[x]=t[p[x]]-d[x];
   for(int y=x+1;y<nold;y++)if(chart&bit[p[x]][p[y]]){
    bm[x][y]=bm[y][x]=1u<<E.size();E.emplace_back(x,y);
   }
  }
  bool found=false;
  for(int h=L[0];h<=7-d[0]&&!found;h++)for(int s=h;s<=7-d[0]&&!found;s++){
   const unsigned Q=(1u<<h)-1,all=(1u<<s)-1;
   const int n=s+nold;
   unsigned S[nold]{},need[nold]{};
   G B{};
   for(int i=0;i<s;i++){B[i]|=1u<<s;B[s]|=1u<<i;}
   auto go=[&](auto&&self,G A,int x,unsigned loss)->bool{
    if(x==nold){
     int D[nold][nold]{},T[nold][nold]{};
     for(int u=0;u<nold;u++)for(int v=u+1;v<nold;v++)if(!bm[u][v]){
      D[u][v]=D[v][u]=max(0,min(L[u],L[v])-2);
      T[u][v]=T[v][u]=max(0,min(L[u]-e[v],L[v]-e[u])-2);
     }
     for(int z=0;z<nold;z++)for(int u=0;u<nold;u++)if(u!=z)
      for(int v=u+1;v<nold;v++)if(v!=z){
       D[u][v]=D[v][u]=max(D[u][v],D[u][z]+D[v][z]-7+d[z]);
       T[u][v]=T[v][u]=max(T[u][v],T[u][z]+T[v][z]-7+d[z]);
      }
     for(int u=1;u<nold;u++)for(int v=u+1;v<nold;v++){
      unsigned U=1u<<(s+u),V=1u<<(s+v),P=bm[0][u]?0:(Q&~S[u]),R=bm[0][v]?0:(Q&~S[v]);
      int inside=pc(S[u]&S[v]);
      int both=min(3,max(0,T[u][v]-inside));
      int shared=min(3,max({0,T[u][v]-inside,D[u][v]-inside}));
      {
       G Z=A;
       for(int i=0;i<shared;i++){
        unsigned M=U|V|(i<both?(P|R):0);
        if(!add(Z,n+i,M))return false;
       }
      }
      if(need[u]&&need[v]&&!bm[u][v]){
       bool pass=false;
       for(unsigned W:{U|V|P,U|V|R}){
        G Z=A;if(add(Z,n,W))pass=true;
       }
       if(!pass){
        G Z=A;
        if(add(Z,n,U|P)&&add(Z,n+1,V|R|(1u<<n)))pass=true;
       }
       if(!pass)return false;
      }
     }
     for(int u=1;u<nold;u++)for(int v=u+1;v<nold;v++)
      if(need[u]&&need[v]&&max(need[u],need[v])>=2){
       G Z=A;
       if(!add(Z,n,(bm[0][u]?0:(Q&~S[u]))|(1u<<(s+u))))return false;
       if(!add(Z,n+1,(bm[0][v]?0:(Q&~S[v]))|(1u<<(s+v))))return false;
      }
     return true;
    }
    unsigned M=0;
    for(int y=0;y<x;y++)if(bm[x][y])M|=1u<<(s+y);
    unsigned same[8]{};
    for(int v=0;v<s;v++){
     for(int u=0;u<v;u++)if((u<h)==(v<h)&&A[u]==A[v])same[v]|=1u<<u;
    }
    for(unsigned mask=0;mask<=all;mask++){
     if(pc(mask)+d[x]>7||(!bm[0][x]&&pc(mask)<min(h,L[x])-2))continue;
     bool ok=true;
     for(unsigned z=mask;z;z&=z-1)if(same[lo(z)]&~mask){ok=false;break;}
     if(!ok)continue;
     int left=max(0,L[x]-pc(mask));
     if(!bm[0][x]&&left>=3&&pc(Q&~mask)>=3)continue;
     for(int y=1;y<x;y++)if(!bm[0][x]&&!bm[0][y]&&(bm[x][y]&~loss)&&(Q&~(mask|S[y]))){ok=false;break;}
     if(!ok)continue;
     G V=A;
     if(!add(V,s+x,mask|M))continue;
     // The old degree budget limits actual incidence with ambient anchor columns.
     S[x]=mask;need[x]=left;
     G Z=V;
     for(int z=0;z<left;z++)if(!add(Z,s+x+1+z,(bm[0][x]?0:(Q&~mask))|(1u<<(s+x)))){ok=false;break;}
     if(!ok)continue;
     if(self(self,V,x+1,loss))return true;
    }
    return false;
   };
   for(unsigned Ls=(1u<<E.size())-1;;Ls=(Ls-1)&((1u<<E.size())-1)){
    if(pc(Ls)==b&&go(go,B,1,Ls)){found=true;break;}
    if(!Ls)break;
   }
  }
  kept+=found;
  if(found){cout<<"W "<<chart<<" "<<b;for(int x:t)cout<<" "<<x;cout<<endl;}
 }
 cout<<"total "<<keys.size()<<" "<<kept<<endl;
}
