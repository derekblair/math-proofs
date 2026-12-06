#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <vector>
using Row=std::array<int,128>;
using Vec=std::array<int,8>;
struct Space {std::array<int,128> pi;};
std::vector<Space> spaces;
std::array<std::vector<Vec>,9> bank;
template<size_t N>void H(std::array<int,N>& v){
 for(size_t d=1;d<N;d*=2)for(size_t b=0;b<N;b+=2*d)
  for(size_t x=b;x<b+d;x++){int A=v[x],B=v[x+d];v[x]=A+B;v[x+d]=A-B;}
}
int center(int x){return ((x%3+4)%3)-1;}
int signAt(int z){return z==12 || z==-4 || z==-20 || z==-36?0:
                         z==-12||z==4||z==20||z==36?1:-1;}
void init(){
 for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b)
   for(int c=b+1;c<128;c++)if((a^c)>c&&(b^c)>c&&(a^b^c)>c){
     Space L{};
     for(unsigned y=0;y<128;y++)
        L.pi[y]=(std::popcount(y&a)&1) | (std::popcount(y&b)&1)*2 |
                 (std::popcount(y&c)&1)*4;
     spaces.push_back(L);
   }
 for(int q=0;q<6561;q++){
   int n=q,w=0;Vec v{};
   for(auto& x:v){x=n%3-1;n/=3;w+=(x!=0);}
   H(v);bank[w].push_back(v);
 }
 assert(spaces.size()==11811);
}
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
std::pair<long long,long long> solve(Row A,int w){
 int minw=0,maxw=w; std::array<std::array<unsigned char,17>,128> allowed{};
 for(int y=0;y<128;y++){
   if(2*std::abs(A[y])>36+6*w)return {0,0};
   for(int T=-8;T<=8;T++){
     int x=signAt(2*A[y]-6*T), z=signAt(2*A[y]+6*T);
     allowed[y][T+8]=(x>=0?1:0)|(z>=0?2:0);
   }
 }
 std::array<int,128> order{};
 for(int i=0;i<128;i++)order[i]=i;
 std::sort(order.begin(),order.end(),[&](int x,int y){return std::abs(A[x])>std::abs(A[y]);});
 long long abs_pass=0,phase_pass=0;
 for(const Space& L:spaces)for(int s=minw;s<=maxw;s++)for(const Vec& T:bank[s]){
    std::array<unsigned,8> eq{};int nr=0;bool ok=true;
    for(unsigned y:order){
      unsigned p=allowed[y][T[L.pi[y]]+8];
      if(!p){ok=false;break;}
      if(p==3)continue;
      int v=addEquation(eq,128|y,p==2);
      if(v<0){ok=false;break;}
      nr+=v;
    }
    if(!ok)continue;
    ++abs_pass;
    for(unsigned phase=0;phase<256;phase++){
      bool ok2=true;
      for(unsigned z:eq)
       if((std::popcount((z&255)&phase)&1)!=(z>>8)){ok2=false;break;}
      if(!ok2)continue;
      Row q{};
      for(unsigned y=0;y<128;y++){
       int sign=1-2*(std::popcount((128|y)&phase)&1);
       int v=signAt(2*A[y]-6*sign*T[L.pi[y]]);
       assert(v>=0);q[y]=v;
      }
      if(rankQuadratic(q)>=6)++phase_pass;
    }
 }
 return {abs_pass,phase_pass};
}
Row row(int r,int sign){
 Row a{};
 for(unsigned x=0;x<128;x++)
    a[x]=center(8-2*std::popcount(x)+(r?sign*(1-2*(std::popcount(x&((1u<<r)-1))&1)):0));
 H(a);return a;
}
std::array<unsigned,3> C{};
long long num=0, max21=0, odd21=0;
int best=999; long long onepass=0,quadpass=0;
void rec(int j,int R){
 if(j==7){
  auto xs=C;std::sort(xs.begin(),xs.end());
  if(std::popcount(xs[0])<2||std::popcount(xs[1])<2||std::popcount(xs[2])<2||
     xs[0]==xs[1]||xs[1]==xs[2])return;
  for(unsigned sig=0;sig<8;sig++){
   Row a{};for(unsigned x=0;x<128;x++){
     int v=8-2*std::popcount(x);
     for(int i=0;i<3;i++)v+=1-2*((std::popcount(x&C[i])^(sig>>i))&1);
     a[x]=center(v);
   }
   H(a);int M=0;bool odd=true;
   for(int x:a){M=std::max(M,std::abs(x));odd&=x%2!=0;}
   ++num;best=std::min(best,M);max21+=M<=21;odd21+=M<=21&&odd;
   if(M>21||!odd)continue;
   for(unsigned c=0;c<256;c++){
     Row q{};bool ok=true;
     for(unsigned y=0;y<128;y++){
        q[y]=signAt(2*a[y]-6*(1-2*(std::popcount((128|y)&c)&1)));
        if(q[y]<0){ok=false;break;}
     }
     onepass+=ok;if(ok&&rankQuadratic(q)>=6)++quadpass;
   }
  }
  return;
 }
 for(int row=R;row<8;row++){
  for(int i=0;i<3;i++)if(row>>i&1)C[i]|=1u<<j;
  rec(j+1,row);
  for(auto& x:C)x&=~(1u<<j);
 }
}
int main(){
 init();
 for(int w:{6,8})for(int k=2;k<=7;k++)for(int s:{1,-1}){
   auto [u,v]=solve(row(k,s),w);
   std::printf("w=%d side 9 extra %d %d signed joins %lld quadratic joins %lld\n",w,k,s,u,v);
   assert(u==0&&v==0);
 }
 rec(0,0);
 assert(num==16320 && best==18 && max21==699 && odd21==497);
 assert(onepass==0 && quadpass==0);
 std::printf("side 11: %lld normalized spectra, %lld odd capped candidates, one-spike joins %lld\n",num,odd21,onepass);
}
