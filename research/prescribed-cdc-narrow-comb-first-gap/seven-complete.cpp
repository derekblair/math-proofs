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

M leaf(int j){M m{};add(m,(1<<j)&31);return m;}
M fork(const M&a,const M&b,int k=1024){return mul(standardLeft(a),standardRight(b),k);}
int main(){
 array<set<M>,64>D;
 for(int j=0;j<6;j++)D[1<<j].insert(leaf(j));
 for(int i=1;i<64;i++)if(__builtin_popcount(i)>1)
  for(int a=(i-1)&i;a;a=(a-1)&i){
   int b=i^a;if(a>b)continue;
   for(auto &x:D[a])for(auto&y:D[b])D[i].insert(fork(x,y));
  }
 vector<M>C(D[63].begin(),D[63].end());set<M> seen(D[63]);
 vector<M>A;
 for(int j=0;j<6;j++)A.push_back(standardRight(leaf(j)));
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)A.push_back(standardRight(fork(leaf(i),leaf(j))));
 uint64_t joins=0;
 for(int i=0;i<C.size();i++){
  M L0=standardLeft(C[i]);
  for(auto&j:A){
   M R=mul(L0,j,64);++joins;
   if(width(R)<=64&&seen.insert(R).second)C.push_back(R);
  }
 }
 cout<<"unrestricted literal/cherry suffix width<=64, "<<D[63].size()<<" seeds; "
     <<C.size()<<" exact profiles "<<joins<<" joins; no K/dominance pruning"<<endl;
 vector<pair<int,M>>all;for(auto&f:C)all.push_back({width(f),f});
 sort(all.begin(),all.end(),[](auto&x,auto&y){return x.first<y.first;});
 auto covers=[&](M const&a){
  int n=width(a);for(auto&[k,b]:all){if(k>n)break;if(sub(b,a))return true;}return false;
 };
 M middle=fork(leaf(1),fork(leaf(0),fork(leaf(2),leaf(3))));
 M trial=fork(leaf(4),fork(middle,fork(leaf(0),leaf(5))));
 assert(width(trial)==60&&marks(trial)==63&&!periodic(trial)&&!covers(trial));
 int total=0,notcovered=0,periodicCount=0,capNear=0;
 int repeated=0,best=1024;
 int pw[6]{1,3,9,27,81,243};
 int top=365; // six unit digits, plus one repeat of mark zero (364+1).
 vector<map<M,string>> DP(top+1);
 for(int j=0;j<6;j++){
    M f{};add(f,(1<<j)&31);DP[pw[j]][f]=to_string(j);
 }
 auto fits=[&](int i,int j){for(int x=0;x<6;x++){if(i%3>j%3)return false;i/=3;j/=3;}return true;};
 for(int u=1;u<=top;u++)if(fits(u,top)){
    for(int i=1;i<=u/2;i++)if(fits(i,u)){
      int j=u-i; assert(fits(j,u));
      for(auto&[a,at]:DP[i])for(auto&[b,bt]:DP[j])
        DP[u].emplace(mul(standardLeft(a),standardRight(b)),"("+at+","+bt+")");
    }
 }
 vector<array<int,1024>> fixed;
 array<int,6> z{0,1,2,3,4,5};
 do {
   array<int,1024> T{};for(int i=0;i<1024;i++)T[i]=perm(i,z);fixed.push_back(T);
 }while(next_permutation(z.begin()+1,z.end()));
 auto minbit=[&](M const&p){
    for(auto &T:fixed){
      M a{};each(p,[&](int v){add(a,T[v]);});if(a<p)return false;
    }
    return true;
 };
 auto cap2key=[&](M const&p){
   uint64_t L=1ULL<<63;
   for(int m=1;m<32;m++){
      int f=0;each(p,[&](int v){
       int word=2*(__builtin_popcount((v>>5)&m)&1)+(__builtin_popcount((v&31)&m)&1);
       f|=1<<word;
      });
      if(!(f&1))L|=1ULL<<m;if(!(f&2))L|=1ULL<<(63^m);
   }
   return L;
 };
 ofstream data("SEVEN.txt");
 for(auto& [x,t]:DP[top])if(minbit(x)){
   ++total;
   if(periodic(x)){++periodicCount;continue;}
   if(covers(x))continue;
   ++notcovered;data<<t<<" "<<width(x)<<" "<<hex<<cap2key(x)<<" ";
   for(auto w:x)data<<w<<" ";data<<dec<<"\n";
   if(width(x)<best){
    best=width(x);
    cout<<"first-basis-gap width "<<best<<" literal "<<t<<" laminar "<<hex<<cap2key(x)<<dec<<endl;
   }
 }
 cout<<"seven leaves label0 repeated, full profiles "<<DP[top].size()<<" S5 orbits "<<total<<" periodic "<<periodicCount<<" no suffix dominance "<<notcovered<<endl;
}
