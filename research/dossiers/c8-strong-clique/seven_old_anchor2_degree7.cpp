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
 int filter=argc>1?atoi(argv[1]):-1;
 string w;set<tuple<int,int,array<int,7>>> keys;
 while(cin>>w){
  if(w!="W"){getline(cin,w);continue;}
  int m,f,b;cin>>m>>f>>b;
  array<int,7> e{};
  for(int &x:e){char a;cin>>x>>a;assert(a==',');}
  int k=f==63?6:f==2047?5:f==32767?4:f==262143?3:f==1048575?2:0;
  if((filter>=0&&k!=filter))continue;
  int c=7-k;
  sort(e.begin(),e.begin()+c);sort(e.begin()+c,e.end());
  keys.insert({k,b,e});
 }
 int kept=0;
 for(auto [k,b,e]:keys){
  int c=7-k;
  array<int,7>L{},d{};for(int x=0;x<7;x++){d[x]=x<c?0:k-1;L[x]=max(1,7-d[x]-e[x]);}
  vector<pair<int,int>> E;unsigned bm[7][7]{};
  for(int x=c;x<7;x++)for(int y=x+1;y<7;y++){bm[x][y]=bm[y][x]=1u<<E.size();E.emplace_back(x,y);}
  bool found=false;
  for(int h=L[0];h<=7&&!found;h++)for(int s=h;s<=7&&!found;s++){
   const unsigned Q=(1u<<h)-1,all=(1u<<s)-1;
   const int n=s+7;
   unsigned S[7]{},need[7]{};
   G B{};
   for(int i=0;i<s;i++){B[i]|=1u<<s;B[s]|=1u<<i;}
   auto go=[&](auto&&self,G A,int x,unsigned loss)->bool{
    if(x==7){
     int D[7][7]{},T[7][7]{};
     for(int u=0;u<7;u++)for(int v=u+1;v<7;v++)if(!bm[u][v]){
      D[u][v]=D[v][u]=max(0,min(L[u],L[v])-2);
      T[u][v]=T[v][u]=max(0,min(L[u]-e[v],L[v]-e[u])-2);
     }
     for(int z=0;z<7;z++)for(int u=0;u<7;u++)if(u!=z)
      for(int v=u+1;v<7;v++)if(v!=z){
       D[u][v]=D[v][u]=max(D[u][v],D[u][z]+D[v][z]-7+d[z]);
       T[u][v]=T[v][u]=max(T[u][v],T[u][z]+T[v][z]-7+d[z]);
      }
     for(int u=1;u<7;u++)for(int v=u+1;v<7;v++){
      unsigned U=1u<<(s+u),V=1u<<(s+v),P=Q&~S[u],R=Q&~S[v];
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
     for(int u=1;u<7;u++)for(int v=u+1;v<7;v++)
      if(need[u]&&need[v]&&max(need[u],need[v])>=2){
       G Z=A;
       if(!add(Z,n,(Q&~S[u])|(1u<<(s+u))))return false;
       if(!add(Z,n+1,(Q&~S[v])|(1u<<(s+v))))return false;
      }
     return true;
    }
    unsigned M=0;
    for(int y=1;y<x;y++)if(x>=c&&y>=c)M|=1u<<(s+y);
    unsigned same[8]{};
    for(int v=0;v<s;v++){
     for(int u=0;u<v;u++)if((u<h)==(v<h)&&A[u]==A[v])same[v]|=1u<<u;
    }
    for(unsigned mask=0;mask<=all;mask++){
     if(pc(mask)+d[x]>7||pc(mask)<min(h,L[x])-2)continue;
     bool ok=true;
     for(unsigned z=mask;z;z&=z-1)if(same[lo(z)]&~mask){ok=false;break;}
     if(!ok)continue;
     int left=max(0,L[x]-pc(mask));
     if(left>=3&&pc(Q&~mask)>=3)continue;
     for(int y=c;y<x;y++)if((bm[x][y]&~loss)&&(Q&~(mask|S[y]))){ok=false;break;}
     if(!ok)continue;
     G V=A;
     if(!add(V,s+x,mask|M))continue;
     // The old degree budget limits actual incidence with ambient anchor columns.
     S[x]=mask;need[x]=left;
     G Z=V;
     for(int z=0;z<left;z++)if(!add(Z,s+x+1+z,(Q&~mask)|(1u<<(s+x)))){ok=false;break;}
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
  if(found){cout<<"W "<<k<<" "<<b;for(int x:e)cout<<" "<<x;cout<<endl;}
 }
 cout<<"total "<<keys.size()<<" "<<kept<<endl;
}
