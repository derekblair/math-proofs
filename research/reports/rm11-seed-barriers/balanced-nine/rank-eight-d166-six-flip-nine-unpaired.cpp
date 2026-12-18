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

std::array<long long,7> scalar{}, joins{}, quadratic{}, ext{}, match{};
Row A{},a{};
std::array<int,6> R{},sg{};
std::array<int,128> order{};
unsigned Xor;
int k;
std::array<bool,128> usable;
void join(int start,int j,unsigned z){
 if(j==k-1){
   unsigned last=z^Xor;
   if(last<unsigned(start)||last>=128||!usable[last])return;
   R[j]=last;sg[j]=a[last];
   Row S{};
   for(int y:order){
     int t=0;for(int q=0;q<k;q++)t+=sg[q]*C[R[q]][y];
     int v=2*A[y]-6*t;
     if(!allowed(v))return;
     S[y]=v==-12||v==4||v==20||v==36;
   }
   ++joins[k];
   if(rankQuadratic(S)<6)return;
   ++quadratic[k];
   Row W{};for(unsigned x=0;x<128;x++)for(int y=0;y<128;y++)W[x]+=(1-2*S[y])*C[x][y];
   for(int q:W)assert(q==0||std::abs(q)==16);
   for(int l=0;l<128;l++){
     bool good=true;
     for(int x=0;x<128;x++)if((W[x]==0)==(W[x^l]==0)){good=false;break;}
     if(!good)continue;
     for(int f:{1,-1}){
       ++ext[k];
       bool ok=true;
       for(int q=0;q<k;q++)if((W[R[q]]+f*W[R[q]^l])/16!=sg[q]){ok=false;break;}
       if(ok){
         ++match[k];
         if(match[k]<5){
           std::printf("match k%d extra %u corr",k,E[0]);
           for(int q=0;q<k;q++)std::printf(" %d:%d",R[q],sg[q]);
           std::printf(" l%d f%d\n",l,f);
         }
       }
     }
   }
   return;
 }
 for(int x=start;x<128;x++)if(usable[x]){
   R[j]=x;sg[j]=a[x];join(x+1,j+1,z^x);
 }
}
void check(){
 if(std::popcount(E[0])<2)return;
 for(unsigned s=0;s<2;s++){
   ++norms;Xor=0;
   for(unsigned x=0;x<128;x++){
     int v=8-2*std::popcount(x);
     for(int j=0;j<1;j++)v+=1-2*((std::popcount(x&E[j])^(s>>j))&1);
     A[x]=a[x]=(v%3+4)%3-1;
     if(a[x])Xor^=x;
   }
   for(int d=1;d<128;d*=2)for(int b=0;b<128;b+=2*d)
     for(int x=b;x<b+d;x++){int u=A[x],v=A[x+d];A[x]=u+v;A[x+d]=u-v;}
   for(k=6;k<=6;k++){
     bool ok=true;
     for(int x=0;x<128&&ok;x++){
       bool p=false;for(int j=-k;j<=k;j+=2)p|=allowed(2*A[x]-6*j);
       ok=p;
     }
     if(!ok)continue;
     ++scalar[k];
     for(int x=0;x<128;x++)order[x]=x;
     auto labels=[](int x){int n=0;for(int j=-k;j<=k;j+=2)n+=allowed(2*A[x]-6*j);return n;};
     std::sort(order.begin(),order.end(),[&](int x,int y){return labels(x)<labels(y);});
     for(int x=0;x<128;x++){
       usable[x]=a[x]!=0;
       for(int y=0;y<128&&usable[x];y++)if(std::abs(A[y])==36)
          usable[x]=(A[y]>0?1:-1)==a[x]*C[x][y];
     }
     join(0,0,0);
   }
 }
}
void rec(int j,int previous){
 if(j==7){check();return;}
 for(int r=previous;r<2;r++){
  for(int c=0;c<1;c++)if(r>>c&1)E[c]|=1u<<j;
  rec(j+1,r);
  for(auto& v:E)v&=~(1u<<j);
 }
}
int main(){
 for(unsigned x=0;x<128;x++)for(unsigned u=0;u<128;u++)
   C[u][x]=1-2*(std::popcount(x&u)&1);
 rec(0,0);
 assert(norms==12 && scalar[6]==2 && joins[6]==23040 && quadratic[6]==23040 && ext[6]==2949120 && match[6]==0);
 std::printf("normalized nine-point rows %lld\n",norms);
 std::printf("k=%d scalar=%lld joins=%lld quadratic=%lld extensions=%lld match=%lld\n",6,scalar[6],joins[6],quadratic[6],ext[6],match[6]);
}
