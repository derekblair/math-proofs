#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
using Point=array<int,4>;
const Point L{0,2,1,3},R{0,3,1,2};
vector<Point> profile(U f){
 vector<Point>P;
 for(U x=f;x;x&=x-1){
  int q=__builtin_ctzll(x),p=q>>3,v=q&7;
  p|=(__builtin_popcount(p)&1)<<3;v|=(1^(__builtin_popcount(v)&1))<<3;
  Point a{};for(int i=0;i<4;i++)a[i]=2*(p>>i&1)+(v>>i&1);
  P.push_back(a);
 }
 return P;
}
struct Check{bool full,dirty;};
Check required(vector<Point> const&v){
 array<unsigned,4> a{};for(auto &w:v)for(int j=0;j<4;j++)a[j]|=1U<<w[j];
 return {all_of(a.begin(),a.end(),[](unsigned i){return i!=1;}),bool((a[2]&1)&&(a[3]&1))};
}
using Spec=array<uint8_t,256>;
Spec shape(vector<Point> const&p){
 array<int,16> a{},b{};
 for(auto&z:p){
  a[4*L[z[2]]+L[z[3]]]|=1<<L[z[0]];
  b[4*R[z[2]]+R[z[3]]]|=1<<R[z[0]];
 }
 Spec s{};
 for(int i=0;i<16;i++)if(a[i]||b[i])++s[16*a[i]+b[i]];
 return s;
}
int mul(int a,int b){int q=0;for(int i=0;i<4;i++)if(a>>i&1)for(int j=0;j<4;j++)if(b>>j&1)q|=1<<(i^j);return q;}
int width(vector<pair<int,int>>const&a,vector<pair<int,int>>const&b,uint8_t vv[256][256]){
 int n=0;for(auto [u,s]:a)for(auto [v,t]:b)n+=s*t*vv[u][v];return n;
}
using P6=array<int,6>;
int ix(P6 z){
 int p=0,v=0;
 for(int i=0;i<5;i++){p+=(z[i]>>1)<<i;v+=(z[i]&1)<<i;}return 32*p+v;
}
bitset<1024> actual(U a,U b){
 auto A=profile(a),B=profile(b);bitset<1024> f;
 for(auto&x:A)for(auto&y:B)for(int k=0;k<2;k++){
  auto l=k?R:L,r=k?L:R;P6 c{};
  c[0]=l[x[0]]^r[y[0]];c[1]=l[x[1]]^r[y[1]];
  c[2]=l[x[2]];c[3]=l[x[3]];c[4]=r[y[2]];c[5]=r[y[3]];
  f.set(ix(c));
 }
 return f;
}
bool kfree(bitset<1024>const&f){
 if(f.count()%4)return true;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  bool p=true;int d=((1<<i)^(1<<j))&31;
  for(int a=0;a<1024;a++)if(f[a]&&(!f[a^d]||!f[a^(32*d)])){p=false;break;}
  if(p)return false;
 }return true;
}
bool allDirty(bitset<1024>const&f){
 unsigned got=0;
 for(int a=0;a<1024;a++)if(f[a]){
  int p=a>>5,v=a&31;p|=(__builtin_popcount(p)&1)<<5;v|=(1^(__builtin_popcount(v)&1))<<5;got|=63^(p|v);
 }
 return got==63;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 ifstream in(argv[1]);U f,g;map<Spec,vector<U>> group;
 int full=0,okay=0;
 while(in>>hex>>f>>g){
  auto p=profile(f);
  auto q=required(p);if(!q.full)continue;++full;
  if(q.dirty){group[shape(p)].push_back(f);++okay;}
 }
 assert(full==9011);
 uint8_t vv[256][256];for(int a=0;a<256;a++)for(int b=0;b<256;b++)
  vv[a][b]=__builtin_popcount(mul(a>>4,b&15)|mul(a&15,b>>4));
 struct X{vector<pair<int,int>> v;vector<U> u;};
 vector<X> A;
 for(auto&[k,V]:group){
  vector<pair<int,int>> w;
  for(int j=0;j<256;j++)if(k[j])w.push_back({j,k[j]});
  A.push_back({w,V});
 }
 cout<<"actual full4 profiles "<<full<<" exclusive-dirty "<<okay<<" pointed spectra "<<A.size()<<endl;
 U pairs=0,low=0,low_raw=0,low_Kfree=0;int best=1024,realBest=1024;
 for(int i=0;i<A.size();i++)for(int j=i;j<A.size();j++){
  int n=width(A[i].v,A[j].v,vv);++pairs;best=min(best,n);
  if(n<=256){
   ++low;
   for(U a:A[i].u)for(U b:A[j].u){
    ++low_raw;
    auto f=actual(a,b);assert(f.count()==n&&allDirty(f));
    if(kfree(f)){
     ++low_Kfree;
     if(n<realBest){realBest=n;cout<<"actual width "<<n<<" Kfree witness raw operands "<<hex<<a<<" "<<b<<dec<<endl;}
    }
   }
  }
 }
 cout<<"relative spectrum pairs "<<pairs<<" width min "<<best<<" <=256 spectra "<<low
     <<" exact low raw joins "<<low_raw<<" K-free low raw joins "<<low_Kfree<<endl;
}
