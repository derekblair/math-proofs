#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using M=array<U,16>;using UU=uint64_t;
using Tab=array<int,256>;
void bit(M& a,int x){a[x/16]|=1U<<(x&15);}
template<class P>void each(M const&a,P f){for(int i=0;i<16;i++)for(U v=a[i];v;v&=v-1)f(i*16+__builtin_ctz(v));}
int npt(M const&a){int x=0;for(U x0:a)x+=__builtin_popcount(x0);return x;}
int parity(int x){return __builtin_popcount(x)&1;}
int support(M const&a){
 int s=0;each(a,[&](int x){int p=x>>4,v=x&15;s|=p|v|((parity(p)|(1^parity(v)))<<4);});return s;
}
int dirty(M const&a){
 int s=0;each(a,[&](int x){
  int p=x>>4,v=x&15;p|=parity(p)<<4;v|=(1^parity(v))<<4;s|=31^(p|v);
 });return s;
}
U trans[16][65536];
M img(M const&a,Tab const&f){M z{};each(a,[&](int x){bit(z,f[x]);});return z;}
M fork(M const&a,M const&b){
 M z{};int p0=0;
 for(int u=0;u<16;u++)for(U vs=a[u];vs;vs&=vs-1){
  int v=__builtin_ctz(vs);
  for(int x=0;x<16;x++){
   U y=trans[v][b[x]];z[u^x]|=y|trans[u^x][y];
  }
  if(++p0%4==0&&npt(z)>64)return z;
 }
 return z;
}
bool pure(M const&a){
 if(npt(a)%4)return false;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  int d=((1<<i)^(1<<j))&15;bool yes=true;
  for(int u=0;u<16;u++)if(a[u^d]!=a[u]||trans[d][a[u]]!=a[u]){yes=false;break;}
  if(yes)return true;
 }
 return false;
}
struct Hash{size_t operator()(M const&a)const{
 UU z=17;for(auto x:a)z=(z^x)*0x9E3779B97F4A7C15ULL;return z^(z>>32);
}};
int main(int argc,char**argv){
 if(argc!=3)return 1;
 for(int y=0;y<16;y++)for(int x=1;x<65536;x++)trans[y][x]=trans[y][x&(x-1)]|(1U<<(__builtin_ctz(x)^y));
 vector<Tab> perms;
 array<int,5> P{0,1,2,3,4};
 do{
  Tab t{};
  for(int x=0;x<256;x++){
   int p=x>>4,v=x&15;p|=parity(p)<<4;v|=(1^parity(v))<<4;int a=0,b=0;
   for(int j=0;j<5;j++){a|=(p>>j&1)<<P[j];b|=(v>>j&1)<<P[j];}
   t[x]=(a&15)*16+(b&15);
  }
  perms.push_back(t);
 }while(next_permutation(P.begin(),P.end()));
 Tab L{},R{};for(int x=0;x<256;x++){L[x]=(x&15)*16+(x>>4);R[x]=(x&15)*16+((x&15)^(x>>4));}
 struct Row{int s;M l;vector<pair<int,M>> variants;};
 vector<Row> rows;unordered_set<M,Hash> allowed;
 int s,n,o,full=0;array<UU,4>w;ifstream f(argv[1]);
 while(f>>dec>>s>>n>>o){
  M a{};for(auto&k:w)f>>hex>>k;
  for(int j=0;j<4;j++)for(int b=0;b<4;b++)a[4*j+b]=(w[j]>>(16*b))&65535;
  assert(n==npt(a)&&s==support(a)&&n<=64&&!pure(a));
  if(s==31){++full;assert(__builtin_popcount(dirty(a))<=3);}
  set<M> orbit;for(auto const&t:perms)orbit.insert(img(a,t));assert(o==orbit.size());
  vector<pair<int,M>> r;for(auto const&v:orbit){assert(allowed.insert(v).second);r.push_back({support(v),img(v,R)});}
  rows.push_back({s,img(a,L),move(r)});
 }
 assert(f.eof());
 ifstream four(argv[2]);string line;int seeds=0;
 while(getline(four,line)){
  UU v;istringstream in(line);in>>hex>>v;M x{};
  for(int i=0;i<64;i++)if(v>>i&1){
   int p=i>>3,q=i&7;
   bit(x,16*(p|(parity(p)<<3))+(q|((1^parity(q))<<3)));
  }
  assert(allowed.contains(x));++seeds;
 }
 UU counted=0,reached=0;
 for(int i=0;i<rows.size();i++)for(int j=i;j<rows.size();j++)
  for(auto &[s,b]:rows[j].variants)if((s|rows[i].s)==31){
   M out=fork(rows[i].l,b);++counted;
   if(npt(out)>64||pure(out))continue;
   if(!allowed.contains(out))return 4;
   ++reached;
  }
 cout<<"independent rowwise closure certificate "<<rows.size()<<" orbit rows / "<<allowed.size()
     <<" labelled, "<<full<<" full, no pointed 4-dirty profile; "<<seeds
     <<" exact proper seeds; "<<counted<<" joins, "<<reached<<" retained joins"<<endl;
}
