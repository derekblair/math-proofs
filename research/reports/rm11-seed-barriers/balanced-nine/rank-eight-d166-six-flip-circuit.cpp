#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <map>
#include <cassert>
#include <cstdlib>
#include <vector>
using namespace std;
int r,e; array<unsigned,4>C;
int scalarRank6[10], magnitudeMatches[10], signedJoins[10];
vector<array<int,64>> pis;
vector<array<int,16>> circuits;
array<int,64>A;
map<vector<int>,int> spectra;
int chi(int a,int b){return 1-2*(popcount(unsigned(a&b))%2);}
int rankOf(const vector<int>& v){int x[6]={},k=0;for(int a:v)for(int i=5;i>=0;--i)if(a>>i&1){if(x[i])a^=x[i];else{x[i]=a;++k;break;}}return k;}
bool allowed(int b){return b==12||b==-4||b==-20||b==-36;}
void spaces(vector<int> U,vector<int> bas,int low){
 if(bas.size()==4){
  array<int,64> pi{};
  for(int y=0;y<64;y++)for(int i=0;i<4;i++)pi[y]|=((1-chi(y,bas[i]))/2)<<i;
  pis.push_back(pi);return;
 }
 for(int x=low;x<64;x++){
  bool ok=true;for(int v:U)if((x^v)<x){ok=false;break;}
  if(!ok)continue;
  auto V=U,B=bas;for(int v:U)V.push_back(v^x);B.push_back(x);
  spaces(V,B,x+1);
 }
}
void init(){
 spaces({0},{},1);
 if(pis.size()!=651)abort();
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
  circuits.push_back(T);
 }
 if(circuits.size()!=28)abort();
}
bool eqadd(array<int,7>& eq,int a,int b){
 for(int k=6;k>=0;k--)if(a>>k&1){
  if(eq[k]){a^=eq[k]&127;b^=eq[k]>>7;}
  else{eq[k]=a|(b<<7);return true;}
 }return !b;
}
void full(const vector<int>& must,const vector<int>& may){
 int sz=7+e;
 for(const auto& pi:pis)for(int z=0;z<16;z++){
  bool valid=true;
  for(int y:must)if(pi[y]!=z){valid=false;break;}
  if(!valid)continue;
  for(int y=0;y<64;y++)if(pi[y]==z&&!binary_search(may.begin(),may.end(),y)){valid=false;break;}
  if(!valid)continue;
  ++magnitudeMatches[sz];
  bool nonspan=false;
  for(int y=0;y<64;y++)if(pi[y]==0&&((A[y]%4!=0)!=(A[0]%4!=0)))nonspan=true;
  if(!nonspan)continue;
  ++scalarRank6[sz];
  for(const auto&T:circuits){
   array<int,7>eq{};bool ok=true;
   for(int y=0;y<64;y++){
    int t=T[pi[y]^z];
    int s0=abs(t)==6?(t>0?1:-1):(t>0?-1:1);
    if(A[y]%4!=0)s0=-s0;
    bool pos=allowed(s0*(4*A[y]-6*t));
    bool neg=allowed(s0*(-4*A[y]-6*t));
    if(!pos&&!neg){ok=false;break;}
    if(pos!=neg&&!eqadd(eq,y|64,neg)){ok=false;break;}
   }
   if(!ok)continue;
   ++signedJoins[sz];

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
 if(r==6)full(must,may);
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
      A[x]=(n%3+4)%3-1;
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
 for(r=5;r<=6;r++)for(e=(r==5?0:1);e<=8-r;e++){
  spectra.clear();rec(0,0);int n=0;for(const auto&[h,k]:spectra)n+=k;
  int sz=r+1+e;
  printf("rank %d size %d scalar candidates %d\n",r,sz,n);
  if(r==5)assert(n==0);
  else {
   assert(n==(sz==8?4:15));
   assert(magnitudeMatches[sz]==(sz==8?64:1227));
   assert(scalarRank6[sz]==(sz==8?32:0));
   assert(signedJoins[sz]==0);
   printf("  peak flats %d; rank-six candidates %d; exact signed joins %d\n",
      magnitudeMatches[sz],scalarRank6[sz],signedJoins[sz]);
  }
 }
}
