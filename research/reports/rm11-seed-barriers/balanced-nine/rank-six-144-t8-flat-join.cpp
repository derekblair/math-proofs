#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
#include <set>
using namespace std;
using U=uint64_t;using V=array<int,8>;
constexpr int A0=0;
struct Row{int e;V mask;vector<V> values;vector<U> ps;};
struct Orbit{int e;vector<V> values;vector<U> ps;vector<V> exterior;};
int move_mask(int mask,const V& g,int shift){
 int s=0;for(int i=0;i<8;i++)if(mask>>i&1)s|=1u<<(g[i]^shift);return s;
}
V perm(V v,const V& g,int shift){V w{};for(int i=0;i<8;i++)w[g[i]^shift]=v[i];return w;}
bool valid(int a,int b,int c){return !(((a^b)&~c)|(c&~(a|b)));}
int main(){
 vector<V> G;
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++)if(a!=b&&c!=a&&c!=b&&c!=(a^b))
  G.push_back({0,a,b,a^b,c,a^c,b^c,a^b^c});
 assert(G.size()==168);
 int ee;
 vector<Row> D;
 while(cin>>ee){
  Row X{};X.e=ee;
  for(int& x:X.mask)assert(cin>>x);
  int v;assert(cin>>v);
  assert(v>0);
  for(int j=0;j<v;j++){
   V R;for(int& x:R)assert(cin>>x);
   X.values.push_back(R);U p;assert(cin>>p);X.ps.push_back(p);
  }
  D.push_back(X);
 }
 assert(D.size()==4&&D[0].e==7&&D[1].e==8&&D[2].e==8&&D[3].e==9);
 array<array<array<int,8>,256>,168> F{};
 for(int h=0;h<168;h++)for(int x=0;x<256;x++)for(int s=0;s<8;s++)
  F[h][x][s]=move_mask(x,G[h],s);
 auto counts=[](int a,int b,int c){return abs(a-b)<=c&&c<=min(8,a+b);};
 using Bits=pair<unsigned,unsigned>;
 auto bits=[](const V& v){
  Bits z{};for(int i=0;i<8;i++)if(v[i]==6)z.first|=1u<<i;else if(v[i]==10)z.second|=1u<<i;
  return z;
 };
 auto omega=[](Bits a,Bits b,Bits c,int want){
  auto [A,U]=a;auto [B,V]=b;auto [C,W]=c;
  if((U&(V|W|B|C))||(V&(W|A|C))||(W&(A|B))||(A&B&C))return false;
  return 24-3*popcount(U|V|W)-popcount(A)-popcount(B)-popcount(C)==want;
 };
 auto norm=[](U z){
  int c=z&1;
  for(int i=0;i<6;i++)if(((z>>(1<<i))&1)!=c)
   for(int a=0;a<64;a++)if(a>>i&1)z^=1ull<<a;
  return z^(c?~0ull:0ull);
 };
 // Polarize and reject singular forms and nonisotropic restriction to the flat directions.
 auto polar=[](U q){
  int g[6]{};
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(q>>((1<<i)|(1<<j))&1){
   if(j<3)return false;
   g[i]|=1<<j;g[j]|=1<<i;
  }
  for(int x=1;x<64;x++){
   int v=0;for(int j=0;j<6;j++)if(x>>j&1)v^=g[j];
   if(!v)return false;
  }
  return true;
 };
 auto image=[&](U q,V g,V h,V shift){
  U y=0;for(U t=q;t;t&=t-1){
   int a=countr_zero(t),x=a>>3,j=a&7;
   y|=1ull<<((g[x]<<3)|(h[j]^shift[x]));
  }
  return norm(y);
 };
 set<array<U,3>> survivors;
 auto prep=[&](const Row& R){
  array<array<vector<Bits>,8>,168> P;
  for(int h=0;h<168;h++)for(int c=0;c<8;c++)for(auto x:R.values)P[h][c].push_back(bits(perm(x,G[h],c)));
  return P;
 };
 const auto&A=D[0];const auto&B=D[0];
 vector<Bits> aBits;for(const auto&a:A.values)aBits.push_back(bits(a));
 auto bBank=prep(B);
 for(size_t ci=0;ci<D.size();ci++){
  const auto&C=D[ci];
  auto cBank=prep(C);
  U quotient=0,linear=0,inside=0,checks=0,hits=0,qhits=0;
  for(auto g:G)for(auto k:G){
   V b=perm(B.mask,g,0),c=perm(C.mask,k,0);
   bool ok=true;for(int x=1;x<8;x++)if(!counts(popcount(unsigned(A.mask[x])),popcount(unsigned(b[x])),popcount(unsigned(c[x])))){ok=false;break;}
   if(!ok)continue;
   quotient++;
   for(int h=0;h<168;h++)for(int j=0;j<168;j++){
    array<U,8>L{};
    for(int x=1;x<8;x++){
     for(int u=0;u<8;u++)for(int v=0;v<8;v++)if(valid(A.mask[x],F[h][b[x]][u],F[j][c[x]][v]))
      L[x]|=1ull<<(u+8*v);
     if(!L[x])break;
    }
    if(any_of(L.begin()+1,L.end(),[](U x){return !x;}))continue;
    linear++;
    U origins=0;
    for(int u=0;u<8;u++)for(int v=0;v<8;v++){
     bool found=false;
     for(auto a:aBits)for(auto bv:bBank[h][u])for(auto cv:cBank[j][v])if(omega(a,bv,cv,10-C.e))found=true;
     if(found)origins|=1ull<<(u+8*v);
    }
    if(!origins)continue;
    inside++;
    auto best=*min_element(G.begin(),G.end(),[&](V p,V q){
     return popcount(L[p[1]])*popcount(L[p[2]])*popcount(L[p[4]])<
            popcount(L[q[1]])*popcount(L[q[2]])*popcount(L[q[4]]);
    });
    for(U z=origins;z;z&=z-1){
     int i0=countr_zero(z);
     for(U x=L[best[1]];x;x&=x-1)for(U y=L[best[2]];y;y&=y-1){
      int u=countr_zero(x),v=countr_zero(y);
      if(!(L[best[3]]>>(u^v^i0)&1))continue;
      for(U t=L[best[4]];t;t&=t-1){
       int w=countr_zero(t);checks++;
       if((L[best[5]]>>(u^w^i0)&1)&&(L[best[6]]>>(v^w^i0)&1)&&(L[best[7]]>>(u^v^w)&1)){
        hits++;
        V bb{},cc{};
        array<int,8> l{i0,u,v,u^v^i0,w,u^w^i0,v^w^i0,u^v^w};
        for(int x=0;x<8;x++){bb[best[x]]=l[x]&7;cc[best[x]]=l[x]>>3;}
        vector<U> pb,pc;
        for(U q:B.ps)pb.push_back(image(q,g,G[h],bb));
        for(U q:C.ps)pc.push_back(image(q,k,G[j],cc));
        for(size_t ia=0;ia<A.ps.size();ia++)for(size_t ib=0;ib<B.ps.size();ib++)for(size_t ic=0;ic<C.ps.size();ic++){
         if(!omega(aBits[ia],bBank[h][bb[0]][ib],cBank[j][cc[0]][ic],10-C.e))continue;
         U pa=norm(A.ps[ia]);
         if(polar(pa^pb[ib]^pc[ic])){
          qhits++;array<U,3> Z{pa,pb[ib],pc[ic]};
          if(Z[1]<Z[0])swap(Z[0],Z[1]);
          survivors.insert(Z);
         }
        }
       }
      }
     }
    }
   }
  }
  cout<<C.e<<" quotient "<<quotient<<" linear "<<linear<<" inside "<<inside<<" checks "<<checks<<" hits "<<hits<<" polar "<<qhits<<" distinct "<<survivors.size()<<endl;
 }
 for(auto r:survivors)cerr<<r[0]<<' '<<r[1]<<' '<<r[2]<<'\n';
}
