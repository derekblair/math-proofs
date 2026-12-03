#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using Row=std::array<int,64>;
struct Base{std::array<int,16> T,S;};
std::vector<Base> B;
std::vector<Row> spaces;
int c(int a,int x){return 1-2*(std::popcount(unsigned(a&x))&1);}
bool allowed(int z){return z==12||z==-4||z==-20||z==-36;}
template<size_t N>void H(std::array<int,N>& v){
 for(size_t d=1;d<N;d*=2)for(size_t b=0;b<N;b+=2*d)
  for(size_t x=b;x<b+d;x++){int A=v[x],B=v[x+d];v[x]=A+B;v[x+d]=A-B;}
}
bool add(std::array<unsigned,14>& eq,unsigned a,int q){
 for(int i=13;i>=0;i--)if(a>>i&1){
   if(eq[i]){a^=eq[i]&16383;q^=eq[i]>>14;}
   else{eq[i]=a|(q<<14);return true;}
 }
 return q==0;
}
void init(){
 for(unsigned m=0;m<65536;m++)if(std::popcount(m)==6){
   std::vector<int> X;int x=0;for(int i=0;i<16;i++)if(m>>i&1){x^=i;X.push_back(i);}
   if(x)continue;
   // An XOR-zero six-set of distinct points is an affine circuit
   // (a proper dependence of four would leave a pair summing to zero).
   unsigned min=m;
   for(int j=1;j<16;j++){unsigned mask=0;for(int i:X)mask|=1u<<(i^j);min=std::min(mask,min);}
   if(m!=min)continue;
   Base f{};
   for(int y=0;y<16;y++){
      int E=0;for(int a:X)E+=c(a,y);
      assert(std::abs(E)==2||std::abs(E)==6);
      f.S[y]=std::abs(E)==6?(E>0?1:-1):(E>0?-1:1);
      f.T[y]=E-2*c(X[0],y);
      assert(f.T[y]==0||std::abs(f.T[y])==4);
   }
   B.push_back(f);
 }
 for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)
  for(int g=b+1;g<64;g++)if((a^g)>g&&(b^g)>g&&(a^b^g)>g){
   int U[]={0,a,b,a^b,g,a^g,b^g,a^b^g};
   for(int d=g+1;d<64;d++){
     bool ok=true;for(int x:U)if((x^d)<d)ok=false;
     if(!ok)continue;
     Row pi{};for(int y=0;y<64;y++)
       pi[y]=((1-c(a,y))/2)|((1-c(b,y))/2)*2|((1-c(g,y))/2)*4|((1-c(d,y))/2)*8;
     spaces.push_back(pi);
   }
  }
 assert(B.size()==28&&spaces.size()==651);
}
int addEquation(std::array<unsigned,8>& eq,unsigned c,unsigned r){
 for(int j=7;j>=0;j--)if(c>>j&1){
   if(eq[j]){c^=eq[j]&255;r^=eq[j]>>8;}
   else{eq[j]=c|(r<<8);return 1;}
 }
 return r? -1:0;
}
int rankQuadratic(std::array<int,128> truth){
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

long long rows,scalar,part,exact,match,quad,bent;
int requiredPaired=1;
void solve(const Row&A){
 ++rows;
 std::array<int,64> order{};
 for(int y=0;y<64;y++){order[y]=y;bool ok=false;for(int t:{0,4,-4})ok|=allowed(4*A[y]-6*t)||allowed(-4*A[y]+6*t);
   if(!ok)return;
 }
 std::sort(order.begin(),order.end(),[&](int x,int y){return std::abs(A[x])>std::abs(A[y]);});
 ++scalar;
 for(const Row& pi:spaces)for(const Base& u:B)for(int z=0;z<16;z++){
   std::array<unsigned,14> eq{};std::array<int,64> allowedPairs{};
   bool good=true;
   for(int y:order){
     int j=pi[y]^z,p=0;
     for(int a=0;a<2;a++)for(int b=0;b<2;b++){
        int D=4*A[y]-6*(1-2*a)*u.T[j];
        if(allowed((1-2*b)*u.S[j]*D))p|=1<<(a+2*b);
     }
     if(!p){good=false;break;}
     allowedPairs[y]=p;
     unsigned ma=64|y, mb=ma<<7;
     if((p&3)==0){if(!add(eq,mb,1)){good=false;break;}}
     if((p&12)==0){if(!add(eq,mb,0)){good=false;break;}}
     if((p&5)==0){if(!add(eq,ma,1)){good=false;break;}}
     if((p&10)==0){if(!add(eq,ma,0)){good=false;break;}}
     if((p&6)==0){if(!add(eq,ma|mb,0)){good=false;break;}}
     if((p&9)==0){if(!add(eq,ma|mb,1)){good=false;break;}}
   }
   if(!good)continue;
   ++part;
   for(unsigned pair=0;pair<16384;pair++){
      bool ok=true;
      for(unsigned v:eq)if((std::popcount((v&16383)&pair)&1)!=(v>>14)){ok=false;break;}
      if(!ok)continue;
      for(int y=0;y<64;y++){
        int a=std::popcount((64|y)&pair)&1;
        int b=std::popcount(((64|y)<<7)&pair)&1;
        if(!(allowedPairs[y]>>(a+2*b)&1)){ok=false;break;}
      }
      exact+=ok;
     if(!ok)continue;
     Row spatial=A,T{};
     for(int y=0;y<64;y++){
       int a=std::popcount((64|y)&pair)&1;
       T[y]=(1-2*a)*u.T[pi[y]^z];
     }
     H(spatial);H(T);
     int paired=-1, pairedCount=0;
     bool same=true;
     for(int i=0;i<64;i++)if(T[i]&&T[i]!=spatial[i]){
       if(pairedCount==requiredPaired||spatial[i]!=0){same=false;break;}
       ++pairedCount;
       paired=i;
     }
     match+=same&&pairedCount==requiredPaired;
     if(!same||pairedCount!=requiredPaired)continue;
     if(requiredPaired==2)continue; // The claimed impossibility is before bent matching.
     std::vector<int> X;for(int x=0;x<64;x++)if(T[x])X.push_back(x);
     assert(X.size()==6);
     std::array<int,128> Q{};
     for(int y=0;y<64;y++){
       int a=std::popcount((64|y)&pair)&1;
       int d=4*A[y]-6*(1-2*a)*u.T[pi[y]^z];
       Q[y]=!(allowed(d));
     }
     for(unsigned lifts=0;lifts<64;lifts++)if(std::popcount(lifts)&1){
       for(int y=0;y<64;y++){
         int v=0;for(int j=0;j<6;j++)v+=(T[X[j]]>0?1:-1)*c(y,X[j])*(1-2*int((lifts>>j)&1));
         assert(std::abs(v)==2||std::abs(v)==6);
         Q[64|y]=(std::abs(v)==6?v<0:v>0);
       }
       if(rankQuadratic(Q)!=6)continue;
       ++quad;
       std::array<int,128> W{};for(int i=0;i<128;i++)W[i]=1-2*Q[i];
       H(W);
       int delta=0;
       while(delta<128&&(W[delta]==0)==(W[0]==0))++delta;
       assert(delta<128);
       for(int l=0;l<128;l++)if((W[l]==0)!=(W[0]==0))for(int a:{1,-1}){
         bool yes=true;
         for(int j=0;j<6;j++){
           int x=X[j]|(int((lifts>>j)&1)<<6);
           if((W[x]+a*W[x^l])/16!=(T[X[j]]>0?1:-1)||(X[j]==paired&&W[x]==0)){yes=false;break;}
         }
         bent+=yes;
       }
     }

   }
 }
}
int e;
std::array<unsigned,2> C{};
void rec(int j,int lower){
 if(j==6){
   for(int i=0;i<e;i++)if(std::popcount(C[i])<2||std::find(C.begin(),C.begin()+i,C[i])!=C.begin()+i)return;
   for(unsigned sig=0;sig<(1u<<e);sig++){
      Row A{};for(unsigned x=0;x<64;x++){
        int v=7-2*std::popcount(x);
        for(int i=0;i<e;i++)v+=(1-2*int((sig>>i)&1))*c(C[i],x);
        A[x]=(v%3+4)%3-1;
      }
      H(A);solve(A);
   }
   return;
 }
 for(int r=lower;r<(1<<e);r++){
   for(int i=0;i<e;i++)if(r>>i&1)C[i]|=1u<<j;
   rec(j+1,r);
   for(auto& x:C)x&=~(1u<<j);
 }
}
int main(int argc,char** argv){
 if(argc>1)requiredPaired=std::atoi(argv[1]);
 assert(requiredPaired==1||requiredPaired==2);
 init();
 for(e=1;e<=1;e++){
  rows=scalar=part=exact=match=quad=bent=0;rec(0,0);
  std::printf("rank6 side=%d rows=%lld scalar=%lld affine=%lld exact=%lld\\n",7+e,rows,scalar,part,exact);
  assert(rows==10&&scalar==2&&part==90&&exact==216&&match==0&&quad==0&&bent==0);
  std::printf("sign joins with %d paired sites %lld\n",requiredPaired,match);

  std::printf("assembled quadratic %lld bent sign matches %lld\n",quad,bent);
  std::fflush(stdout);
 }
}
