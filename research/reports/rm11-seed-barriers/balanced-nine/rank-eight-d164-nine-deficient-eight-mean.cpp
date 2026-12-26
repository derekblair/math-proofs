#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;
using Row=array<int,64>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
void H(Row& a){for(int d=1;d<64;d*=2)for(int x=0;x<64;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
bool pal(int z){return z==12||z==-4||z==-20||z==-36;}
Row a,B;
vector<int> pos,neg;
array<int,8>X;
int start,peak;
long long sets,xors,circuits,palettes,inside,outside;
int affRank(){
 int R[6]={},r=0;
 for(int j=1;j<8;j++){
  int x=X[j]^X[0];
  for(int i=5;i>=0;i--)if(x>>i&1){if(R[i])x^=R[i];else{R[i]=x;r++;break;}}
 }
 return r;
}
void test(int xor0){
 ++sets;
 if(xor0)return;
 ++xors;
 if(affRank()!=6)return;
 ++circuits;
 Row phase{};
 for(int y=0;y<64;y++){
  int T=0;
  for(int x:X)T+=a[x]*chi(x,y);
  int n=(8-T)/2;
  assert(n&1);
  int s=-1+2*((n>>1)&1); // minus sigma0
  if(!pal(s*(4*B[y]-6*T)))return;
  phase[y]=-s; // the absent-half phase sigma0
 }
 ++palettes;
 Row W=phase;H(W);
 Row row{};
 vector<int>Z,V;
 for(int x=0;x<64;x++){
  assert(W[x]==8||W[x]==-8);
  W[x]/=8;
  if(!a[x]){Z.push_back(x);row[x]=W[x];}
  else if(find(X.begin(),X.end(),x)==X.end())V.push_back(x);
 }
 for(int x:X)row[x]=-W[x];
 H(row);
 auto meanOK=[](int m){return m<=6&&m>=-18&&((6-m)%4==0);};
 // Opposite singleton in the phase support, so its contribution
 // is -2 W(z) and exactly one initially allowed sign must turn.
 for(int t:V)for(int x:Z){
  bool ok=true;
  for(int y=0;y<64;y++)if(!meanOK(phase[y]*(row[y]-2*W[t]*chi(t,y)-2*W[x]*chi(x,y)))){ok=false;break;}
  inside+=ok;
 }
 // Opposite singleton off the phase support, so it is absent
 // from the mean, and exactly two initially allowed signs turn.
 for(int x:Z)for(int z:Z)if(x<z){
  bool ok=true;
  for(int y=0;y<64;y++)if(!meanOK(phase[y]*(row[y]-2*W[x]*chi(x,y)-2*W[z]*chi(z,y)))){ok=false;break;}
  outside+=ok;
 }
}
void rec(int j,int at,int xor0){
 if(j==8){test(xor0);return;}
 for(int i=at;i+8-j<=int(pos.size());i++){
  X[j]=pos[i];rec(j+1,i+1,xor0^pos[i]);
 }
}
int main(){
 for(int y:{51,55}){
  Row s{};for(int x:{0,1,2,4,8,16,32,15,y})s[x]=1;
  H(s);
  for(int x=0;x<64;x++)a[x]=(s[x]+130)%3-1;
  B=a;H(B);
  peak=max_element(B.begin(),B.end())-B.begin();
  assert(B[peak]==18);
  pos.clear();neg.clear();
  for(int x=0;x<64;x++)if(a[x]){
   if(a[x]*chi(x,peak)==1)pos.push_back(x);
   else neg.push_back(x);
  }
  sets=xors=circuits=palettes=inside=outside=0;
  for(int x:neg){X[0]=x;rec(1,0,x);}
  printf("shape=%d pos=%zu neg=%zu sets=%lld xor0=%lld circuits=%lld palette=%lld means_in=%lld means_out=%lld\n",y,pos.size(),neg.size(),sets,xors,circuits,palettes,inside,outside);
  fflush(stdout);
 }
}
