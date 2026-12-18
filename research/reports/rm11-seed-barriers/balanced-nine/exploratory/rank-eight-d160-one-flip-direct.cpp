#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
using R=array<int,128>;
constexpr int nv=128;
array<U,nv> ch{};
int pc(U u){return popcount(uint64_t(u))+popcount(uint64_t(u>>64));}
int par(int u){return popcount(unsigned(u))&1;}
U B(int x){return U(1)<<x;}
bool pal(int z){return z==12||z==-4||z==-20||z==-36;}
void H(R& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){
 int v=a[x],w=a[x|d];a[x]=v+w;a[x|d]=v-w;
}}
struct Ternary { U pos,neg; };
Ternary center(const vector<int>& E,const vector<int>& S){
 R v{};for(int x:{0,1,2,4,8,16,32,64})v[x]=1;
 for(size_t j=0;j<E.size();j++) {
  assert(0<E[j]&&E[j]<128&&!v[E[j]]&&(S[j]==1||S[j]==-1));
  v[E[j]]=S[j];
 }
 H(v);Ternary a{};
 for(int x=0;x<128;x++){
  int z=(130-v[x])%3-1;
  if(z==1)a.pos|=B(x);else if(z==-1)a.neg|=B(x);
 }
 return a;
}
Ternary extend(Ternary p,U negTerm){
 U plus=~negTerm,zero=~(p.pos|p.neg);
 return {(p.neg&plus)|(zero&negTerm),(zero&plus)|(p.pos&negTerm)};
}
array<long long,2> phase{},pins{};
long long seen=0;
void test(const vector<int>& E,const vector<int>& S,Ternary a,int extra=-1,int sign=1){
 ++seen;
 U mask=a.pos|a.neg;int w=pc(mask),k=w%2,xr=0;
 for(int j=0;j<7;j++)xr|=(pc(mask&ch[1<<j])&1)<<j;
 if(!k&&xr)return;
 int f=0;
 if(k){
  if(!(mask&B(xr)))return;
  f=(a.pos&B(xr))?1:-1;
 }
 R q{};const int A0=pc(a.pos)-pc(a.neg);
 for(int y=0;y<128;y++){
  int W=2*(A0-2*(pc(ch[y]&a.pos)-pc(ch[y]&a.neg)))-6*f*(1-2*par(xr&y));
  if(!pal(W)&&!pal(-W))return;
  q[y]=!pal(W);
 }
 R coeff=q;
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)coeff[x]^=coeff[x^d];
 for(int x=0;x<128;x++)if(popcount(unsigned(x))>2&&coeff[x])return;
 array<int,7> piv{};int rank=0;
 for(int i=0;i<7;i++){
  int row=0;
  for(int j=0;j<7;j++)if(i!=j)row|=coeff[(1<<i)|(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(row>>j&1){if(piv[j])row^=piv[j];else{piv[j]=row;++rank;break;}}
 }
 if(rank!=6)return;
 ++phase[k];
 if(k){
  int hat=0;for(int y=0;y<128;y++)hat+=(1-2*q[y])*(1-2*par(xr&y));
  if(hat&&hat!=16*f)return;
 }
 ++pins[k];
 vector<pair<int,int>> out;
 for(size_t i=0;i<E.size();i++)out.emplace_back(E[i],S[i]);
 if(extra>=0)out.emplace_back(extra,sign);
 sort(out.begin(),out.end());
 cout<<int(out.size()+8)<<" 7 "<<w<<' '<<k<<" full";
 for(auto [x,s]:out)cout<<' '<<x;
 for(auto [x,s]:out)cout<<' '<<s;
 // At k=1 this is the odd-correction flag at zero, not a free choice.
 cout<<' '<<(f<0)<<'\n';
}
int main(int argc,char**argv){
 assert(argc==3);int n=stoi(argv[1]);string mode=argv[2];assert(9<=n&&n<=16&&(mode=="coord"||mode=="extend"));
 for(int x=0;x<128;x++)for(int y=0;y<128;y++)if(par(x&y))ch[x]|=B(y);
 const int d=n-8-(mode=="extend");
 vector<int>E(d),S(d);
 while(cin>>E[0]){
  for(int j=1;j<d;j++)cin>>E[j];
  for(int& s:S)cin>>s;
  assert(cin);
  if(mode=="coord"){test(E,S,center(E,S));continue;}
  U occupied=0;for(int x:{0,1,2,4,8,16,32,64})occupied|=B(x);
  for(int x:E){assert(!(occupied&B(x)));occupied|=B(x);}
  for(int s=0;s<(1<<d);s++){
   for(int i=0;i<d;i++)S[i]=1-2*(s>>i&1);
   auto a=center(E,S);
   for(int x=0;x<128;x++)if(!(occupied&B(x))){
    const auto plus=extend(a,ch[x]), minus=extend(a,~ch[x]);
    if((seen&8191)==0){
     auto F=E,G=S;F.push_back(x);G.push_back(1);
     auto p=center(F,G);G.back()=-1;auto m=center(F,G);
     assert(p.pos==plus.pos&&p.neg==plus.neg&&m.pos==minus.pos&&m.neg==minus.neg);
    }
    test(E,S,plus,x,1);
    test(E,S,minus,x,-1);
   }
  }
 }
 cerr<<"tested="<<seen<<" rank0="<<phase[0]<<" rank1="<<phase[1]<<" pins0="<<pins[0]<<" pins1="<<pins[1]<<'\n';
}
