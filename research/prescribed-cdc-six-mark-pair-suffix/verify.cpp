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
bool kneser(int m,int n){
 for(int g=0,h=1;g<=6;g++,h*=2)
  if((max(10-g,(m+h-1)/h)+max(10-g,(n+h-1)/h)-1)*h<=512)return false;
 return true;
}
struct Row{M f,left;vector<M> right;int n,count;};
int main(int argc,char**argv){
 if(argc!=2)return 1;
 vector<Row> rows;vector<pair<int,M>> all;
 ifstream in(argv[1]);int s,n,k;U u;UU w;string tree;
 vector<array<int,1024>> perms;
 array<int,6> p{0,1,2,3,4,5};
 do{
  array<int,1024>T{};for(int i=0;i<1024;i++)T[i]=perm(i,p);perms.push_back(T);
 }while(next_permutation(p.begin(),p.end()));
 while(in>>dec>>s>>n>>k){
  M f{};for(int j=0;j<16;j++){in>>hex>>w;f[2*j]=U(w);f[2*j+1]=U(w>>32);}
  in>>tree;if(s!=63)continue;
  assert(marks(f)==63&&width(f)==n&&n<=512&&affine_condition(f));
  set<M> orbit;
  for(auto const&T:perms){
   M a{};each(f,[&](int z){add(a,T[z]);});orbit.insert(a);
  }
  assert(orbit.size()==k);
  Row q{f,standardLeft(f),{},n,k};
  for(auto const& a:orbit){all.push_back({n,a});q.right.push_back(standardRight(a));}
  rows.push_back(move(q));
 }
 assert(rows.size()==1013&&all.size()==632745);
 sort(all.begin(),all.end(),[](auto const& a,auto const& b){return a.first<b.first;});
 auto covers=[&](M const&a){
  int n=width(a);
  for(auto&[k,b]:all){if(k>n)break;if(sub(b,a))return true;}return false;
 };
 array<set<M>,64>D;
 for(int j=0;j<6;j++){M f{};add(f,(1<<j)&31);D[1<<j].insert(f);}
 for(int i=1;i<64;i++)if(__builtin_popcount(i)>1)
  for(int a=(i-1)&i;a;a=(a-1)&i){
   int b=i^a;if(a>b)continue;
   for(auto&x:D[a])for(auto&y:D[b])D[i].insert(mul(standardLeft(x),standardRight(y)));
  }
 assert(D[63].size()==945);
 for(auto &x:D[63])assert(covers(x));
 int small=0;
 vector<M> alphabet;
 for(int j=0;j<6;j++){
  M f{};add(f,(1<<j)&31);alphabet.push_back(standardRight(f));
 }
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)
  for(auto& q:D[(1<<a)|(1<<b)])alphabet.push_back(standardRight(q));
 assert(alphabet.size()==21);
 for(auto&R:rows)for(auto&q:alphabet){
  auto m=mul(R.left,q,512);
  if(width(m)>512||periodic(m))continue;
  assert(covers(m));++small;
 }
 cout<<"independent closed coverage: literal seeds "<<D[63].size()<<" unary joins "<<rows.size()*21<<" including "<<small<<" nontrivial dominated outputs"<<endl;
 UU done=0,shortcuts=0;
 for(int i=0;i<rows.size();i++)for(int j=0;j<=i;j++){
  auto&A=rows[i];auto&B=rows[j];
  done+=B.count;
  if(kneser(A.n,B.n)){shortcuts+=B.count;continue;}
  for(const auto&m:B.right)if(width(mul(A.left,m,512))<=512)return 4;
 }
 cout<<"independent full/full majority "<<done<<" joins "<<shortcuts<<" via Kneser and remainder explicit"<<endl;
}
