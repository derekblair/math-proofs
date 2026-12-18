#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;using A=array<int,64>;
void fw(A& a){for(int d=1;d<64;d*=2)for(int x=0;x<64;x++)if(!(x&d)){int u=a[x],v=a[x+d];a[x]=u+v;a[x+d]=u-v;}}
int main(int argc,char**argv){
 assert(argc==2);int target=atoi(argv[1]);set<A> Yout;
 array<unsigned,64> mons{};
 for(int x=0;x<64;x++){
  mons[x]=1u|((unsigned)x<<1);int j=7;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++,j++)if((x>>a&1)&&(x>>b&1))mons[x]|=1u<<j;
 }
 array<unsigned,16>C{};
 for(int i=0;i<256;i++){
  int y=0,k=0;for(int j=0;j<4;j++){int u=(i>>(2*j))&3;y+=-14+8*u;k+=u==1||u==2;}
  C[(y/4+14)/2]|=1u<<k;
 }
 U signedWords=0,weightOK=0,quadraticOK=0,bentOK=0,rangeOK=0;
 for(U S,s;cin>>S>>s;){
  assert(!s&&S);
  array<unsigned,7>B{};vector<int>E;
  for(U v=S;v;v&=v-1){
   int x=countr_zero(v);unsigned q=x|64;
   for(int j=6;j>=0;j--)if(q>>j&1){if(B[j])q^=B[j];else{B[j]=q;break;}}
   if(!q)E.push_back(x);
  }
  for(unsigned i=0;i<(1u<<E.size());i++){
   ++signedWords;
   A e{};for(U v=S;v;v&=v-1)e[countr_zero(v)]=1;
   for(unsigned j=0;j<E.size();j++)if(i>>j&1)e[E[j]]=-1;
   fw(e);int n=0;
   for(int&x:e){x=(x+130)%3-1;n+=x!=0;}
   if(n!=target)continue;
   ++weightOK;
   array<unsigned,22>G{};bool ok=true;
   for(int x=0;x<64;x++)if(e[x]){
    unsigned r=mons[x]|(unsigned(e[x]<0)<<22);
    while(r&((1u<<22)-1)){
     int k=bit_width(r&((1u<<22)-1))-1;
     if(G[k])r^=G[k];else{G[k]=r;break;}
    }
    if(r==(1u<<22)){ok=false;break;}
   }
   if(!ok)continue;
   ++quadraticOK;
   vector<unsigned>L{0};
   for(int j=0;j<22;j++){
    if(G[j]){
     for(unsigned& u:L)if((popcount(u&G[j])%2)^(G[j]>>22))u|=1u<<j;
    }else{
     size_t l=L.size();for(size_t k=0;k<l;k++)L.push_back(L[k]|(1u<<j));
    }
   }
   A D=e;fw(D);
   for(unsigned q:L){
    A F{};for(int x=0;x<64;x++)F[x]=1-2*(popcount(mons[x]&q)%2);
    fw(F);
    if(!all_of(F.begin(),F.end(),[](int v){return abs(v)==8;}))continue;
    ++bentOK;
    A Y{};bool ok=true;
    for(int a=0;a<64;a++){Y[a]=-8+(F[a]>0?D[a]:-D[a]);if(Y[a]<-14||Y[a]>10){ok=false;break;}}
    if(!ok)continue;
    ++rangeOK;
    U k=1;
    for(int y:Y){
     U l=0;for(unsigned r=C[(y+14)/2];r;r&=r-1)l|=k<<countr_zero(r);
     k=l&((1u<<17)-1);
    }
    if(k>>16&1)Yout.insert(Y);
   }
  }
 }
 cerr<<"signed "<<signedWords<<" weight "<<weightOK<<" quadratic "<<quadraticOK<<" bent "<<bentOK<<" cap "<<rangeOK<<" means "<<Yout.size()<<endl;
 for(auto& Y:Yout){cout<<16;for(int y:Y)cout<<' '<<y;cout<<'\n';}
}
