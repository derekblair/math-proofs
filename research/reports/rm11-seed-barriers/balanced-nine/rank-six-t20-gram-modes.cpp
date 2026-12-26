#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,64>;
struct Form{U q,phase;};
struct Ternary{U pos,neg;};
Ternary add(Ternary a,U negative,U universe){
 U zero=universe^(a.pos|a.neg);
 return {(zero&~negative)|(a.neg&negative),(a.pos&~negative)|(zero&negative)};
}
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))&1);}
int main(int argc,char**argv){
 assert(argc==4||argc==5);
 int mode=argc>4?atoi(argv[4]):0;assert(0<=mode&&mode<=2);
 int t=atoi(argv[1]),w=atoi(argv[2]),r=atoi(argv[3]),n=t-w,cap=36-t;
 assert((r==5||r==6)&&n>r&&n<=20);
 const int M=1<<r;
 array<unsigned,64> pairmask{};
 array<U,64> charmask{};
 for(int x=0;x<64;x++){
  int k=0;
  for(int i=0;i<r;i++)for(int j=i+1;j<r;j++,k++)
   if((x>>i&1)&&(x>>j&1))pairmask[x]|=1u<<k;
  for(int a=0;a<64;a++)if(chi(a,x)<0)charmask[a]|=1ull<<x;
 }
 vector<Form> forms;
 for(unsigned u=0;u<(1u<<(r*(r-1)/2));u++){
  array<int,6> g{};int k=0;
  for(int i=0;i<r;i++)for(int j=i+1;j<r;j++,k++)if(u>>k&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  int radical=0,dim=0;
  for(int b=1;b<M;b++){
   bool zero=true;
   for(int i=0;i<r;i++)if(popcount(unsigned(b&g[i]))&1){zero=false;break;}
   if(zero){radical=b;dim++;}
  }
  if(dim!=(r==5?1:0))continue;
  if(r==5){int j=countr_zero(unsigned(radical));g[j]|=32;g[5]=1<<j;}
  U seen=0,q=0,phase=0;
  for(int b=0;b<64;b++){
   int a=0;
   for(int i=0;i<6;i++)a|=(popcount(unsigned(b&g[i]))&1)<<i;
   seen|=1ull<<a;
   bool v=popcount(pairmask[b&31]&u)&1;
   if(r==6)v=popcount(pairmask[b]&u)&1;
   else v^=(bool(b&32)&&bool(b&g[5]));
   if(v){q|=1ull<<b;phase|=1ull<<a;}
  }
  assert(seen==~0ull);
  if(popcount(q)>32)phase=~phase;
  forms.push_back({q,phase});
 }
 assert(forms.size()==size_t(r==6?13888:868));
 vector<int>B{0},D;
 for(int j=0;j<r;j++)B.push_back(1<<j);
 U bmask=0;for(int b:B)bmask|=1ull<<b;
 const U universe=M==64?~0ull:((1ull<<M)-1);
 array<U,64> freq{};
 Ternary initial{};
 for(int x=0;x<M;x++){
  for(int j=0;j<M;j++)if(chi(j,x)<0)freq[x]|=1ull<<j;
  if(!(bmask>>x&1))D.push_back(x);
  else initial=add(initial,freq[x],universe);
 }
 vector<U> phases;
 if(w==0)phases={0};
 else if(w==1){
  phases={0,~charmask[M-1]};
  for(int j=0;j<r;j++)phases.push_back(charmask[1<<j]);
 }else for(int a=0;a<2*M;a++){U H=charmask[a%M]^(a>=M?~0ull:0ull);if(popcount(H&bmask)<=w)phases.push_back(H);}
 set<W> roots;
 map<int,long long> signed_forms;
 long long forms_checked=0,positive=0;
 auto lift=[&](U S,U signs){
   for(auto [q,phase]:forms)for(U a:phases){
    U flips=(q^signs^a)&S;
    if(popcount(flips)!=w)continue;
    forms_checked++;
    W means{};bool ok=true;
    for(int j=0;j<64;j++){
     U neg=q^charmask[j];
     int v=t-2*(popcount(neg&S)+popcount(neg&flips));
     means[j]=-8+((phase>>j&1)?-v:v);
     if(means[j]<-14){ok=false;break;}
    }
    if(ok){positive++;roots.insert(means);}
   }
 };
 auto rec=[&]<int k>(auto&& self,int i,U S,U signs,Ternary a)->void{
  if constexpr(k==0){
   int nz=popcount(a.pos|a.neg)*64/M;
   if(nz>cap)return;
   signed_forms[nz]++;
   if(mode==1){cout<<S<<' '<<signs<<'\n';return;}
   lift(S,signs);
  }else for(;i<=(int)D.size()-k;i++){
   const int x=D[i];
   self.template operator()<k-1>(self,i+1,S|(1ull<<x),signs,add(a,freq[x],universe));
   self.template operator()<k-1>(self,i+1,S|(1ull<<x),signs|(1ull<<x),add(a,freq[x]^universe,universe));
  }
 };
 if(mode==2){
   for(U S,s;cin>>S>>s;){
    assert(popcount(S)==n&&(bmask&S)==bmask&&!(s&bmask));
    lift(S,s);
   }
 }else
 switch(n-r-1){
  case 0:rec.template operator()<0>(rec,0,bmask,0,initial);break;
  case 1:rec.template operator()<1>(rec,0,bmask,0,initial);break;
  case 2:rec.template operator()<2>(rec,0,bmask,0,initial);break;
  case 3:rec.template operator()<3>(rec,0,bmask,0,initial);break;
  case 4:rec.template operator()<4>(rec,0,bmask,0,initial);break;
  case 5:rec.template operator()<5>(rec,0,bmask,0,initial);break;
  case 6:rec.template operator()<6>(rec,0,bmask,0,initial);break;
  case 7:rec.template operator()<7>(rec,0,bmask,0,initial);break;
  case 8:rec.template operator()<8>(rec,0,bmask,0,initial);break;
  case 9:rec.template operator()<9>(rec,0,bmask,0,initial);break;
  case 10:rec.template operator()<10>(rec,0,bmask,0,initial);break;
  case 11:rec.template operator()<11>(rec,0,bmask,0,initial);break;
  case 12:rec.template operator()<12>(rec,0,bmask,0,initial);break;
  default:assert(false);
 }
 cerr<<"t "<<t<<" w "<<w<<" r "<<r<<" signed forms";for(auto [o,n]:signed_forms)cerr<<" "<<o<<":"<<n;cerr<<endl;
 cerr<<forms_checked<<" matched "<<positive<<" real "<<roots.size()<<" distinct means"<<endl;
 map<int,int> tally;
 for(auto y:roots){
  int nz=0;for(int u:y)nz+=(u+8)%3!=0;tally[nz]++;
  for(int u:y)cout<<u<<' ';cout<<'\n';
 }
 for(auto [o,n]:tally)cerr<<o<<" "<<n<<endl;
}
