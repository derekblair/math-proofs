#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,24>;
int lo(unsigned s){return __builtin_ctz(s);}
int pc(unsigned s){return __builtin_popcount(s);}
G add(G A,int n,unsigned N){A[n]=N;for(unsigned q=N;q;q&=q-1)A[lo(q)]|=1u<<n;return A;}
bool fit(const G&A,unsigned N){if(pc(N)>7)return false;for(;N;N&=N-1)if(pc(A[lo(N)])>=7)return false;return true;}
bool c8(const G&A,int root){
 auto go=[&](auto&&self,int v,unsigned R,int len)->bool{
  if(len==7)return A[v]>>root&1;
  for(unsigned q=R&A[v];q;q&=q-1)if(self(self,lo(q),R^(q&-q),len+1))return true;
  return false;};
 return go(go,root,(1u<<root)-1,0);
}
int main(int argc,char**argv){
 const int j=argc>1?atoi(argv[1]):9;
 assert(j==9);
 string s;int C;
 unsigned P[2][2]={{0,1},{1,0}};
 array<int,20> total{},left{};
 while(cin>>s){
  if(s!="FC"){getline(cin,s);continue;}
  if(!(cin>>C)||C<15||C>19)return 2;
  const int K=(1<<j)-1;
  G J{};for(int i=0;i<j;i++)if(!(cin>>J[i])||J[i]>K)return 2;
  if(any_of(J.begin(),J.end(),[](unsigned x){return pc(x)>7;}))continue;
  total[C]++;
  auto cover=[&](unsigned M){unsigned R=K^M;for(unsigned q=R;q;q&=q-1)if(J[lo(q)]&R)return false;return true;};
  vector<unsigned> masks;
  for(unsigned a=0;a<=K;a++)if(fit(J,a)&&!c8(add(J,j,a),j))masks.push_back(a);
  array<vector<unsigned>,512> B;
  for(unsigned a:masks)for(unsigned b:masks)if(cover(a|b))B[a].push_back(b);
  auto petals=[&](G A,int n,unsigned a,unsigned root,int need){
   if(need<=0)return true;
   auto go=[&](auto&&self,G L,int at,int first)->bool{
    if(at==need)return true;
    for(int i=first;i<int(B[a].size());i++){
     unsigned m=B[a][i]|root;
     if(!fit(L,m))continue;
     G N=add(L,n+at,m);
     if(!c8(N,n+at)&&self(self,N,at+1,i))return true;
    }
    return false;
   };
   return go(go,A,0,0);
  };
  bool keep=false;
  for(unsigned M=0;M<2&&!keep;M++){
   int m=pc(M);
   array<int,2>d{};for(int x=0;x<2;x++)for(int y=0;y<2;y++)if(M&P[x][y])d[x]++;
   for(unsigned lost=M;;lost=(lost-1)&M){
    int budget=C-15-m-pc(lost);
    if(budget>=0){
     unsigned H=M^lost,a[2]{};
     // For these actual loss/budget cases pad only the slacks.
     for(int r0=0;r0<=budget&&!keep;r0++){
      int r[2]={r0,budget-r0};
      auto go=[&](auto&&self,G L,int x)->bool{
       if(x==2){
        for(int u=0;u<2;u++)if(!petals(L,j+2,a[u],1u<<(j+u),7-d[u]-r[u]-pc(a[u])))return false;
        for(int u=0;u<2;u++)for(int v=u+1;v<2;v++)if(!(M&P[u][v])){
         int q=7-d[u]-r[u]-pc(a[u]),t=7-d[v]-r[v]-pc(a[v]);
         if(q<1||t<1)continue;
         unsigned U=1u<<(j+u),V=1u<<(j+v);
         bool pass=false;
         for(unsigned z:masks)if(!pass&&(cover(a[u]|z)||cover(a[v]|z))){
          unsigned zz=z|U|V;
          if(fit(L,zz)&&!c8(add(L,j+2,zz),j+2))pass=true;
         }
         for(unsigned z:B[a[u]])if(!pass&&fit(L,z|U)){
          G N=add(L,j+2,z|U);
          if(c8(N,j+2))continue;
          for(unsigned w:B[a[v]])if(!pass&&fit(N,w|V|(1u<<(j+2)))){
           if(!c8(add(N,j+3,w|V|(1u<<(j+2))),j+3))pass=true;
          }
         }
         if(!pass)return false;
        }
        return true;
       }
       for(unsigned z:masks){
        if(pc(z)+d[x]>7)continue;
        bool ok=true;unsigned N=z;
        for(int y=0;y<x;y++){
         if(M&P[x][y])N|=1u<<(j+y);
         if((H&P[x][y])&&!cover(z|a[y])){ok=false;break;}
        }
        if(!ok||!fit(L,N))continue;
        G A=add(L,j+x,N);if(c8(A,j+x))continue;
        if(!petals(A,j+1+x,z,1u<<(j+x),7-d[x]-r[x]-pc(z)))continue;
        a[x]=z;if(self(self,A,x+1))return true;
       }
       return false;
      };
      if(go(go,J,0)){
       keep=true;cout<<"W "<<C<<" "<<M<<" "<<H;for(int z:r)cout<<" "<<z;cout<<";";for(int z:a)cout<<" "<<z;cout<<";";for(int x=0;x<j;x++)cout<<" "<<J[x];cout<<endl;
      }
     }
    }
    if(!lost||keep)break;
   }
  }
  left[C]+=keep;
 }
 for(int c=15;c<=19;c++)if(total[c])cout<<c<<" "<<total[c]<<" "<<left[c]<<endl;
}
