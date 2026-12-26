#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <map>
#include <cassert>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
int r,e; array<unsigned,4>C;
long long scalarRank6[11]{}, magnitudeMatches[11]{}, signedJoins[11]{}, inverseMatches[11]{}, pinMatches[11]{}, budgetMatches[11]{}, meanMatches[11]{};
map<pair<int,int>,long long> profiles;
vector<array<int,64>> pis;
vector<array<int,4>> basis;
vector<array<int,16>> circuits;
vector<unsigned> circuitMasks;
array<int,64>A,spatial;
map<vector<int>,int> spectra;
int chi(int a,int b){return 1-2*(popcount(unsigned(a&b))%2);}
int rankOf(const vector<int>& v){int x[6]={},k=0;for(int a:v)for(int i=5;i>=0;--i)if(a>>i&1){if(x[i])a^=x[i];else{x[i]=a;++k;break;}}return k;}
bool allowed(int b){return b==12||b==-4||b==-20||b==-36;}
void spaces(vector<int> U,vector<int> bas,int low){
 if(bas.size()==4){
  array<int,64> pi{};
  for(int y=0;y<(1<<r);y++)for(int i=0;i<4;i++)pi[y]|=((1-chi(y,bas[i]))/2)<<i;
  pis.push_back(pi);basis.push_back({bas[0],bas[1],bas[2],bas[3]});return;
 }
 for(int x=low;x<(1<<r);x++){
  bool ok=true;for(int v:U)if((x^v)<x){ok=false;break;}
  if(!ok)continue;
  auto V=U,B=bas;for(int v:U)V.push_back(v^x);B.push_back(x);
  spaces(V,B,x+1);
 }
}
void init(){
 for(unsigned m=0;m<65536;m++)if(popcount(m)==6){
  unsigned least=m;int xor0=0;
  for(int a=0;a<16;a++)if(m>>a&1)xor0^=a;
  if(xor0)continue;
  for(int x=1;x<16;x++){
   unsigned other=0;for(int a=0;a<16;a++)if(m>>a&1)other|=1u<<(a^x);
   least=min(least,other);
  }
  if(least!=m)continue;
  array<int,16>T{};
  for(int y=0;y<16;y++)for(int a=0;a<16;a++)if(m>>a&1)T[y]+=chi(a,y);
  circuits.push_back(T);circuitMasks.push_back(m);
 }
 if(circuits.size()!=28)abort();
}
bool eqadd(array<int,7>& eq,int a,int b){
 for(int k=6;k>=0;k--)if(a>>k&1){
  if(eq[k]){a^=eq[k]&127;b^=eq[k]>>7;}
  else{eq[k]=a|(b<<7);return true;}
 }return !b;
}
using Row=array<int,128>;
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,const Row& a,int loss){
 int j=0;
 while(j<128&&(!W[j]==!W[0]))++j;
 assert(j<128);
 vector<int>Z,P;
 Row root{}, outphase{};
 for(int x=0;x<128;x++){
  outphase[x]=sig[x]*chi(x,j);
  if(W[x])continue;
  assert(abs(W[x^j])==16);
  if(!a[x]){Z.push_back(x);root[x]=W[x^j]/16;}
  else if(find(X.begin(),X.end(),x)!=X.end())root[x]=-W[x^j]/16;
  else P.push_back(x);
 }
 H(root);
 int radical=0;
 for(int r=1;r<128;r++){
  bool flat=true;
  for(int x=0;x<128;x++)if(bool(W[x])!=(bool(W[0])^(chi(x,r)<0))){flat=false;break;}
  if(flat){radical=r;break;}
 }
 assert(radical);
 vector<int> ys;for(int y=0;y<128;y++)if(y<(y^radical))ys.push_back(y);
 std::sort(ys.begin(),ys.end(),[&](int x,int y){
  return std::abs(root[x]*outphase[x]+6)>std::abs(root[y]*outphase[y]+6);
 });
 vector<int>mod;
 auto leaf=[&](){
  int lo=0,hi=0;
  for(int y:ys){
   int z=root[y];
   for(int x:mod)z-=2*(W[x^j]/16)*chi(x,y);
   int m=z*outphase[y];
   if(m>6||m<-18||(6-m)%4)return false;
   // Minimal/maximal number of nonzero mod-3 entries in a
   // pair, given only its signed mean.
   switch(m){
    case 6:case -18: break;
    case 2:case -14: ++lo;++hi;break;
    case -2:case -10: ++lo;hi+=2;break;
    case -6: hi+=2;break;
   }
   if(lo>17)return false;
  }
  return hi>=17;
 };
 auto zrec=[&](auto&& self,int at,int k)->bool{
  if(!k)return leaf();
  for(int i=at;i+k<=int(Z.size());i++){
   mod.push_back(Z[i]);
   bool ok=self(self,i+1,k-1);
   mod.pop_back();
   if(ok)return true;
  }
  return false;
 };
 auto prec=[&](auto&& self,int at,int k,int f)->bool{
  if(!k)return zrec(zrec,0,f);
  for(int i=at;i+k<=int(P.size());i++){
   mod.push_back(P[i]);
   bool ok=self(self,i+1,k-1,f);
   mod.pop_back();
   if(ok)return true;
  }
  return false;
 };
 int left=7-int(X.size());
 for(int nr=0;nr<=left&&nr<=loss;nr++)if(prec(prec,0,nr,loss-nr))return true;
 return false;
}
void opposite(const int* lpos,const int* lsign,int c,int v){
 int k=10;
 assert(r==6);
 Row q{},a7{};int w=0;
 vector<int>X(lpos,lpos+6);
 for(int x=0;x<128;x++){a7[x]=(1-2*c)*spatial[(x&63)^v];w+=a7[x]!=0;}
 for(int y=0;y<128;y++){
  int T=0;for(int i=0;i<6;i++)T+=lsign[i]*chi(lpos[i],y);
  int n=(6-T)/2;
  assert(n%2==0);
  bool flip=y<64&&A[y]%4!=0;
  q[y]=1-2*(((n>>1)&1)^flip);
 }
 Row W=q;H(W);
 for(int x:W)assert(x==0||abs(x)==16);
 for(int i=0;i<6;i++)if(W[lpos[i]]&&W[lpos[i]]!=16*lsign[i])return;
 ++pinMatches[k];
 int up=0;for(int x=0;x<128;x++)if(!W[x]&&!a7[x])++up;
 for(int x:X)if(!W[x])--up;
 int arg=17+135-w+3;
 assert(arg%3==0);
 int need=72-2*arg/3;
 if(up<need||(up-need)%2)return;
 ++budgetMatches[k];++profiles[{w,up-need}];
 meanMatches[k]+=meanScreen(q,W,X,a7,(up-need)/2);
}
void full(const vector<int>& must,const vector<int>& may){
 int sz=7+e;
 for(size_t ri=0;ri<pis.size();ri++)for(int z=0;z<16;z++){
  const auto& pi=pis[ri];
  bool valid=true;
  for(int y:must)if(pi[y]!=z){valid=false;break;}
  if(!valid)continue;
  for(int y=0;y<(1<<r);y++)if(pi[y]==z&&!binary_search(may.begin(),may.end(),y)){valid=false;break;}
  if(!valid)continue;
  ++magnitudeMatches[sz];
  bool nonspan=false;
  for(int y=0;y<(1<<r);y++)if(pi[y]==0&&((A[y]%4!=0)!=(A[0]%4!=0)))nonspan=true;
  if(r==6&&!nonspan)continue;
  ++scalarRank6[sz];
  for(size_t ci=0;ci<circuits.size();ci++){
   const auto &T=circuits[ci];
   array<int,7>eq{};bool ok=true;
   for(int y=0;y<(1<<r);y++){
    int t=T[pi[y]^z];
    int s0=abs(t)==6?(t>0?1:-1):(t>0?-1:1);
    if(r==5||A[y]%4!=0)s0=-s0;
    int a=(256>>r)*A[y];
    bool pos=allowed(s0*(a-6*t));
    bool neg=allowed(s0*(-a-6*t));
    if(!pos&&!neg){ok=false;break;}
    if(pos!=neg&&!eqadd(eq,y|64,neg)){ok=false;break;}
   }
   if(!ok)continue;
   ++signedJoins[sz];
   // lambda(y)=(-1)^c chi(v,y) multiplies A, so in space
   // it translates the normalized inverse and changes its sign.
   int lpos[6],lsign[6],n=0;
   for(int h=0;h<16;h++)if(circuitMasks[ci]>>h&1){
    int x=0;for(int b=0;b<4;b++)if(h>>b&1)x^=basis[ri][b];
    lpos[n]=x;lsign[n]=chi(h,z);++n;
   }
   assert(n==6);
   for(int c=0;c<2;c++)for(int v=0;v<(1<<r);v++){
    bool match=true;
    for(int i=0;i<6;i++)if(spatial[lpos[i]^v]*(1-2*c)!=lsign[i]){match=false;break;}
    if(!match)continue;
    for(int u:eq)if(u&&((u>>7)!=(c^(popcount(unsigned((u&63)&v))&1)))){match=false;break;}
    inverseMatches[sz]+=match;
    if(match&&r==6)opposite(lpos,lsign,c,v);
   }

  }
 }
}
void solve(){
 vector<int> must, may, hist(40);
 for(int y=0;y<(1<<r);y++){
    int z=abs(A[y]);hist[z]++;
    bool normal=r==5?(z==1||z==3):(z==0||z==2||z==4||z==6||z==8||z==12);
    bool peak=r==5?(z==3||z==5||z==7||z==9):(z==0||z==4||z==6||z==8||z==10||z==12||z==14||z==18);
    if(!normal&&!peak)return;
    if(!normal)must.push_back(y);
    if(peak)may.push_back(y);
 }
 full(must,may); return;
 if(must.empty()){spectra[hist]++;return;}
 int base=must[0];
 vector<int> need;
 for(int y:must)need.push_back(y^base);
 int required=rankOf(need);
 // On a rank-five/six hull the projected circuit has rank four.
 for(int dim:{r-4}){
   if(required>dim)continue;
   for(int a:may)for(int b:may)for(int c:may){
    if(dim==1&&(b!=base||c!=base))continue;
    if(dim==2&&c!=base)continue;
    int gens[]={a^base,b^base,c^base};
    if(rankOf(vector<int>(gens,gens+dim))!=dim)continue;
    vector<int> flat;
    for(int code=0;code<(1<<dim);code++){
      int y=base;for(int i=0;i<dim;i++)if(code>>i&1)y^=gens[i];
      flat.push_back(y);
    }
    bool good=true;
    for(int y:flat)if(!binary_search(may.begin(),may.end(),y)){good=false;break;}
    if(!good)continue;
    for(int y:must)if(find(flat.begin(),flat.end(),y)==flat.end()){good=false;break;}
    if(good){spectra[hist]++;return;}
   }
 }
}
void rec(int i,int lower){
 if(i==r){
    for(int j=0;j<e;j++)if(popcount(C[j])<2||find(C.begin(),C.begin()+j,C[j])!=C.begin()+j)return;
    for(int signs=0;signs<(1<<e);signs++){for(int x=0;x<(1<<r);x++){
      int n=1+r-2*popcount(unsigned(x));
      for(int j=0;j<e;j++)n+=chi(C[j],x)*(1-2*(signs>>j&1));
      A[x]=spatial[x]=(n%3+4)%3-1;
    }
    for(int d=1;d<(1<<r);d*=2)for(int x=0;x<(1<<r);x++)if(!(x&d)){int s=A[x],t=A[x|d];A[x]=s+t;A[x|d]=s-t;}
    solve();
   }
   return;
 }
 for(int a=lower;a<(1<<e);a++){for(int j=0;j<e;j++)if(a>>j&1)C[j]|=1u<<i;rec(i+1,a);for(auto& v:C)v&=~(1u<<i);}
}
int main(){
 init();
 for(r=5;r<=6;r++){
  pis.clear();basis.clear();spaces({0},{},1);
  assert(pis.size()==(r==5?31:651));
  e=9-r;
  for(int i=0;i<11;i++)scalarRank6[i]=magnitudeMatches[i]=signedJoins[i]=inverseMatches[i]=0;
  spectra.clear();rec(0,0);
  printf("rank %d size 10 flats %lld rank6 %lld palette %lld inverse %lld pins %lld budget %lld means %lld\n",r,magnitudeMatches[10],scalarRank6[10],signedJoins[10],inverseMatches[10],pinMatches[10],budgetMatches[10],meanMatches[10]);
  for(auto [wh,n]:profiles)printf("w %d margin %d count %lld\n",wh.first,wh.second,n);
  fflush(stdout);
 }
}
