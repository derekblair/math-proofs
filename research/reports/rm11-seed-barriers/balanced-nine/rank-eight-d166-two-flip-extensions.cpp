// Exhaustive integer magnitude screen for a full-rank ten-point half-row
// coupled to the signed Walsh transform of two spatial spikes.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
using Row=std::array<int,128>;
std::array<Row,128> C{};
std::array<unsigned,3> E{};
int extra;
long long norms=0, scalarPass=0, pairpass=0;
bool allowed(int x){int a=std::abs(x);return a==4||a==12||a==20||a==36;}
int addEquation(std::array<unsigned,8>& eq,unsigned c,unsigned r){
 for(int j=7;j>=0;j--)if(c>>j&1){
   if(eq[j]){c^=eq[j]&255;r^=eq[j]>>8;}
   else{eq[j]=c|(r<<8);return 1;}
 }
 return r? -1:0;
}
int rankQuadratic(Row truth){
 for(int b=1;b<128;b*=2)
  for(int a=0;a<128;a++)if(a&b)truth[a]^=truth[a^b];
 for(unsigned a=0;a<128;a++)if(truth[a]&&std::popcount(a)>2)return -1;
 std::array<unsigned,8> rows{};int r=0;
 for(int i=0;i<7;i++){
   unsigned x=0;for(int j=0;j<7;j++)if(i!=j&&truth[(1<<i)^(1<<j)])x|=1u<<j;
   r+=addEquation(rows,x,0);
 }
 return r;
}

long long quadpass=0,ext=0,extSign=0,joinEnergy=0;
void check(){
 for(int j=0;j<extra;j++)if(std::popcount(E[j])<2||std::find(E.begin(),E.begin()+j,E[j])!=E.begin()+j)return;
 for(unsigned s=0;s<(1u<<extra);s++){
   Row A{};
   for(unsigned x=0;x<128;x++){
     int v=8-2*std::popcount(x);
     for(int j=0;j<extra;j++)v+=1-2*((std::popcount(x&E[j])^(s>>j))&1);
     A[x]=(v%3+4)%3-1;
   }
   const Row spatial=A;
   for(int d=1;d<128;d*=2)for(int b=0;b<128;b+=2*d)
     for(int x=b;x<b+d;x++){int u=A[x],v=A[x+d];A[x]=u+v;A[x+d]=u-v;}
   ++norms;
   assert(std::any_of(A.begin(),A.end(),[](int z){return !allowed(2*z);}));
   assert(std::any_of(A.begin(),A.end(),[](int z){return !allowed(2*z-6)&&!allowed(2*z+6);}));
   std::array<unsigned,128> masks{};
   bool ok=true;
   for(int x=0;x<128&&ok;x++){
      for(int j=-1;j<=1;j++)if(allowed(2*A[x]-12*j))masks[x]|=1u<<(j+1);
      ok=masks[x]!=0;
   }
   if(!ok)continue;
   ++scalarPass;
   std::array<int,128> order{};
   for(int x=0;x<128;x++)order[x]=x;
   std::sort(order.begin(),order.end(),[&](int a,int b){return std::popcount(masks[a])<std::popcount(masks[b]);});
   for(int u=0;u<128;u++)for(int v=u+1;v<128;v++)for(int p:{1,-1})for(int q:{1,-1}){
     if(spatial[u]!=p || spatial[v]!=q)continue;
     bool pass=true;
     for(int x:order){
       int j=(p*C[u][x]+q*C[v][x])/2;
       if(!(masks[x]&(1u<<(j+1)))){pass=false;break;}
     }
     pairpass+=pass;
     if(pass){
       Row S{};
       for(int x=0;x<128;x++){
         int z=2*A[x]-6*(p*C[u][x]+q*C[v][x]);
         // Four possible b-signs: +12, -4, -20, -36.
         S[x]=(z==-12||z==4||z==20||z==36);
       }
       if(rankQuadratic(S)>=6) {
         ++quadpass;
         Row W{};for(unsigned x=0;x<128;x++)for(int y=0;y<128;y++)W[x]+=(1-2*S[y])*C[x][y];
         for(int x:W)assert(x==0||std::abs(x)==16);
         bool some=false;
         for(int l=0;l<128;l++){
           bool good=true;
           for(int x=0;x<128;x++)if((W[x]==0)==(W[x^l]==0)){good=false;break;}
           if(!good)continue;
           for(int a:{1,-1}){
             ++ext;
             auto e0=[&](int x){return (W[x]+a*W[x^l])/16;};
             if(e0(u)!=p||e0(v)!=q)continue;
             ++extSign;
             some=true;
           }
         }
         joinEnergy+=some;
       }
     }
   }
 }
}
void rec(int j,int previous){
 if(j==7){check();return;}
 for(int r=previous;r<(1<<extra);r++){
  for(int c=0;c<extra;c++)if(r>>c&1)E[c]|=1u<<j;
  rec(j+1,r);
  for(auto& v:E)v&=~(1u<<j);
 }
}
int main(){
 for(unsigned x=0;x<128;x++)for(unsigned u=0;u<128;u++)
   C[u][x]=1-2*(std::popcount(x&u)&1);
 for(extra=2;extra<=3;extra++){
   norms=scalarPass=pairpass=quadpass=ext=extSign=joinEnergy=0;
   rec(0,0);
   if(extra==2)assert(norms==300&&scalarPass==34&&pairpass==288&&quadpass==144&&ext==18432);
   else assert(norms==16320&&scalarPass==485&&pairpass==1488&&quadpass==0&&ext==0);
   assert(extSign==0&&joinEnergy==0);
   std::printf("Side %d: %lld forms, %lld pair joins, %lld quadratic joins, %lld bent extensions, %lld matching signs\n",8+extra,norms,pairpass,quadpass,ext,extSign);
 }
 assert(29*29+255*25<256*29);
}
