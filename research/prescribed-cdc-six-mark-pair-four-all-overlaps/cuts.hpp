#include "base.hpp"
using Cut=array<uint8_t,64>;
struct RootState { F f; Cut c; auto operator<=>(RootState const&)const=default; };
static_assert(sizeof(RootState)==192 && endian::native==endian::little);
struct RH{size_t operator()(RootState const&f)const{size_t x=H{}(f.f);for(auto a:f.c)x=(x^a)*0x9e3779b97f4a7c15ULL;return x;}};
array<array<uint8_t,64>,720> actsC;
void c_init(){
 init();
 for(int p=0;p<720;p++)for(int h=0;h<64;h++)for(int j=0;j<6;j++)if(h>>j&1)actsC[p][h]|=1<<perms[p][j];
}
bool keep(int m){ return popcount(unsigned(m))==1||popcount(unsigned(m))==5; }
Cut projection(Cut c) { for(int m=0;m<64;m++)if(!keep(m))c[m]=0;return c; }
Cut cap(Cut const& c,int n){
 Cut t{};for(int m=0;m<64;m++)if(keep(m)){
  int d=m>>n&1;
  t[m]=min({4,c[m]+d,c[63^m]+(2-d)});
 }
 return t;
}
F mono(F const&a,int i){
 F z{};int bit=(1<<i)&31;int c=32*bit+bit,b=32*bit;
 each(a,[&](int x){on(z,L[x]^c);on(z,R[x]^b);});
 return z;
}
RootState norm(RootState const&s){
 array<pair<uint64_t,int>,6> q{};
 array<int,6> z{},u{},b{};
 each(s.f,[&](int x){int p=hi(x),v=lo(x);for(int i=0;i<6;i++){
   int a=2*(p>>i&1)+(v>>i&1);
   z[i]+=a==0;u[i]+=a==1;b[i]+=a==2;
 }});
 for(int i=0;i<6;i++)q[i]={((uint64_t)z[i]<<26)|((uint64_t)u[i]<<16)|((uint64_t)b[i]<<6)|((uint64_t)s.c[1<<i]<<3)|s.c[63^(1<<i)],i};
 sort(q.begin(),q.end());
 P p;RootState best;bool first=true;
 auto emit=[&](){
  int j=pidx.at(p);auto y=img(s.f,actions[j]);
  if(!first&&y>best.f)return;
  Cut t;for(int i=0;i<64;i++)t[actsC[j][i]]=s.c[i];
  RootState a{y,t};
  if(first||a<best){first=false;best=a;}
 };
 auto go=[&](auto const&self,int l)->void {
  if(l==6){emit();return;}
  int r=l+1;while(r<6&&q[r].first==q[l].first)++r;
  array<int,6> t{};for(int i=l;i<r;i++)t[i]=q[i].second;
  do{for(int i=l;i<r;i++)p[t[i]]=i;self(self,r);}while(next_permutation(t.begin()+l,t.begin()+r));
 };go(go,0);
 return best;
}
int useful(Cut const&c){
 int s=0; for(int i=0;i<6;i++)s+=c[1<<i];return s;
}
