#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using M=array<U,32>;using UU=uint64_t;
void add(M& a,int z){a[z>>5]|=1U<<(z&31);}
template<class F>void each(const M&a,F op){
 for(int i=0;i<32;i++)for(auto w=a[i];w;w&=w-1)op(32*i+__builtin_ctz(w));
}
int width(const M&a){int n=0;for(U x:a)n+=__builtin_popcount(x);return n;}
bool sub(const M&a,const M&b){for(int i=0;i<32;i++)if(a[i]&~b[i])return false;return true;}
U shift(U u,int y){
 if(y&1)u=((u&0x55555555)<<1)|((u&0xAAAAAAAA)>>1);
 if(y&2)u=((u&0x33333333)<<2)|((u&0xCCCCCCCC)>>2);
 if(y&4)u=((u&0x0F0F0F0F)<<4)|((u&0xF0F0F0F0)>>4);
 if(y&8)u=((u&0x00FF00FF)<<8)|((u&0xFF00FF00)>>8);
 if(y&16)u=(u<<16)|(u>>16);
 return u;
}
bool periodic(const M&a){
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  int t=((1<<i)^(1<<j))&31;bool q=true;
  for(int x=0;x<32;x++)if(a[x]!=a[x^t]||a[x]!=shift(a[x],t)){q=false;break;}
  if(q)return true;
 }
 return false;
}
int l(int a){return (a&31)*32+(a>>5);}
int r(int a){return (a&31)*32+((a>>5)^(a&31));}
M standardLeft(const M&a){M m{};each(a,[&](int u){add(m,l(u));});return m;}
M standardRight(const M&a){M m{};each(a,[&](int u){add(m,r(u));});return m;}
M mul(const M&a,const M&b,int stop=1024){
 M y{};int run=0;
 for(int p=0;p<32;p++)for(U u=a[p];u;u&=u-1){
  int v=__builtin_ctz(u);
  for(int q=0;q<32;q++){
   U d=shift(b[q],v);y[p^q]|=d|shift(d,p^q);
  }
  if(++run%4==0&&width(y)>stop)return y;
 }
 return y;
}
int marks(const M&a){
 int o=0;each(a,[&](int u){
  int p=u>>5,v=u&31;o|=p|v|(((__builtin_popcount(p)&1)||(1^(__builtin_popcount(v)&1)))<<5);
 });return o;
}
int perm(int u,const array<int,6>&p){
 int h=u>>5,v=u&31;
 h|=(__builtin_popcount(h)&1)<<5;v|=(1^(__builtin_popcount(v)&1))<<5;
 int X=0,Y=0;for(int j=0;j<6;j++){X|=(h>>j&1)<<p[j];Y|=(v>>j&1)<<p[j];}
 return (X&31)*32+(Y&31);
}
int gf_rank(const M&a){
 int z0=-1;array<int,10> r{};
 each(a,[&](int u){
  if(z0<0){z0=u;return;}int v=u^z0;
  for(int k=9;k>=0&&v;k--)if(v>>k&1){
   if(r[k])v^=r[k];else{r[k]=v;break;}
  }
 });
 return count_if(r.begin(),r.end(),[](int x){return x!=0;});
}
bool affine_condition(const M&a){
 int n=gf_rank(a);
 if(n==10)return true;
 if(n!=9)return false;
 for(int m=1;m<32;m++){
  bool have=true;
  each(a,[&](int x){if(!(__builtin_popcount((x>>5)&m)&1))have=false;});
  if(have)return true;
 }
 return false;
}

using Orb=vector<pair<int,M>>;
struct Row{M f,l;int n,s;Orb orb;};
int main(int argc,char**argv){
 if(argc!=2)return 1;
 vector<Row> rows;
 array<vector<pair<int,M>>,64>D;
 ifstream in(argv[1]);int S,n,k;UU w;string tree;
 vector<array<int,1024>> perm6,perm5;
 array<int,6> p{0,1,2,3,4,5};
 do{
  array<int,1024>T{};for(int i=0;i<1024;i++)T[i]=perm(i,p);
  perm6.push_back(T);if(p[0]<=1&&p[1]<=1)perm5.push_back(T);
 }while(next_permutation(p.begin(),p.end()));
 auto expand=[&](M const& f,const auto& ps){
  set<M> orb;
  for(auto&T:ps){
   M a{};each(f,[&](int z){add(a,T[z]);});orb.insert(a);
  }
  return orb;
 };
 array<int,7>count0{},count1{};
 set<M>full;
 while(in>>dec>>S>>n>>k){
  M f{};for(int j=0;j<16;j++){in>>hex>>w;f[2*j]=U(w);f[2*j+1]=U(w>>32);}
  in>>tree;
  assert(S==marks(f)&&n==width(f));
  assert(!periodic(f)&&n<=512);
  auto orbit=expand(f,perm5);assert(k==orbit.size());
  count0[__builtin_popcount(S)]++;
  Row q{f,standardLeft(f),n,S,{}};
  for(auto &m:orbit){
   int s=marks(m);q.orb.push_back({s,standardRight(m)});D[s].push_back({n,m});
   count1[__builtin_popcount(s)]++;
  }
  if(S==63)full.insert(*expand(f,perm6).begin());
  rows.push_back(move(q));
 }
 assert(in.eof());
 for(auto& a:D)sort(a.begin(),a.end(),[](auto&x,auto&y){return x.first<y.first;});
 auto covers=[&](M const& a,int s){
  int n=width(a);for(auto&[k,b]:D[s]){if(k>n)break;if(sub(b,a))return true;}return false;
 };
 for(int j=0;j<6;j++){M f{};add(f,(1<<j)&31);assert(covers(f,1<<j));}
 int q=0,good=0,large=0,pure=0;
 for(int i=0;i<rows.size();i++)for(int j=i;j<rows.size();j++)for(auto& [m,R]:rows[j].orb){
  const auto &a=rows[i];
  if((a.s&m)&~3)continue;
  auto out=mul(a.l,R,512);++q;
  if(width(out)>512){assert((a.s|m)==63);++large;continue;}
  if(periodic(out)){++pure;continue;}
  assert(marks(out)==(a.s|m)&&covers(out,a.s|m));++good;
 }
 cout<<"token proof verified complete; "<<rows.size()<<" labelled orbit records, independent closure joins "
     <<q<<" covered "<<good<<" large "<<large<<" periodic "<<pure<<endl;
 cout<<"orbit/literal supports";for(int i=1;i<=6;i++)cout<<" "<<count0[i]<<"/"<<count1[i];cout<<endl;
 vector<M>FF(full.begin(),full.end());
 vector<vector<M>> right;
 for(auto& a:FF){
  vector<M> R;for(auto&v:expand(a,perm6))R.push_back(standardRight(v));right.push_back(move(R));
 }
 UU joins=0,small=0,small_pure=0;int least=1024; UU early=0;
 for(int i=0;i<FF.size();i++){
  M a=standardLeft(FF[i]);
  for(int j=0;j<=i;j++)for(auto& b:right[j]){
    M R=mul(a,b,512);int n=width(R);
    least=min(least,n);++joins;
    if(n<=512){++small;if(periodic(R))++small_pure;}
  }
 }
 cout<<"independent S6 terminal orbits "<<FF.size()<<", relative joins "<<joins<<", least certified partial width "
     <<least<<", small "<<small<<", periodic small "<<small_pure<<endl;
}
