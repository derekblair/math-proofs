#include <unordered_set>
#include "packed.cpp"
#include <map>
#include <set>
#include <tuple>

struct Head{uint32_t low;uint8_t scalar,cut;auto operator<=>(Head const&)const=default;};
struct End{uint32_t low;uint8_t a,b,x,y,xy;auto operator<=>(End const&)const=default;};
int bitHi(int z,int i){
 int s=0;
 for(int j=0;j<5;j++)s^=(z>>(2*j+1))&1;
 return i<5?((z>>(2*i+1))&1):s;
}
int low(int z){
 int a=0;for(int j=0;j<5;j++)a|=((z>>(2*j))&1)<<j;return a;
}
uint32_t xorprod(uint32_t a,uint32_t b){
 uint32_t v=0;
 for(;a;a&=a-1)for(uint32_t c=b;c;c&=c-1)v|=1u<<(countr_zero(a)^countr_zero(c));
 return v;
}
uint32_t swaplow(uint32_t a){
 uint32_t b=0;
 for(;a;a&=a-1){int z=countr_zero(a),d=(z^(z>>1))&1;b|=1u<<(z^(3*d));}
 return b;
}
#ifndef STRICT_LIB
int main(int argc,char**argv){
 if(argc!=2&&argc!=3)return 2;init();initC();initJ();
 set<Head> T,V;
 ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f))continue;
  set<pair<F,int>> done;
  const unsigned al=cabs(f);
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);int ct=get(cp(c,k),1);
   if(!done.insert({g,ct}).second)continue;
   uint32_t tlo=0,vlo=0;int ts=0,vs=0;
   const unsigned gl=al?cabs(g):0;
   each(g,[&](int z){
    auto x=colJ[1][1][z],y=colJ[0][0][z];
    tlo|=1u<<low(x);ts|=1<<((z>>4)&1);
    if(gl>>(z>>4)&1){vlo|=1u<<low(y);vs|=1<<((z>>4)&1);}
   });
   T.insert({tlo,uint8_t(ts),uint8_t(ct)});if(gl)V.insert({vlo,uint8_t(vs),uint8_t(ct)});
  }
 }
 cerr<<"head sizes T "<<T.size()<<" V "<<V.size()<<endl;
 int compat[18][18]{};
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){compat[i][j]|=a+c>=4&&b+d>=4;});});
 set<End> ends;
 for(auto t:T)for(auto v:V)ends.insert({xorprod(t.low,v.low),t.scalar,v.scalar,uint8_t(product[t.cut][2]),uint8_t(product[v.cut][2]),uint8_t(product[t.cut][v.cut])});
 cerr<<"endpoint cohorts "<<ends.size()<<endl;
 using Key=tuple<uint32_t,uint8_t,uint8_t>;
 map<Key,vector<End>> groups;
 for(auto a:ends)groups[{a.low,a.a,a.b}].push_back(a);
 vector<tuple<uint32_t,Key,vector<End> const*>> right;
 for(auto const&[q,v]:groups)right.push_back({swaplow(get<0>(q)),q,&v});
 cerr<<"projection groups "<<groups.size()<<endl;
 uint64_t total=uint64_t(ends.size())*ends.size(),chi=0,n=0,geom=0;
 for(auto const&[k,A]:groups){
  auto [lo,p,q]=k;
  for(auto const&[sw,key,pB]:right){
   auto [old,s,t]=key;
   if(lo&sw || ((p&t)&&(q&s)))continue;
   auto const&B=*pB;chi+=uint64_t(A.size())*B.size();
   bool yes=false;
   for(auto a:A)for(auto b:B)if(compat[a.x][b.y]&&compat[a.y][b.x]&&compat[a.xy][b.xy]){
    yes=true;
    if(n++<20||argc==3)cout<<hex<<a.low<<" "<<b.low<<dec<<" shorts "<<int(a.a)<<int(a.b)<<int(b.a)<<int(b.b)<<" caps "<<int(a.x)<<","<<int(a.y)<<","<<int(a.xy)<<" "<<int(b.x)<<","<<int(b.y)<<","<<int(b.xy)<<endl;
   }
   geom+=yes;
  }
 }
 cout<<"cohort pairs "<<total<<" strict-line miss "<<chi<<" 3-cut relaxed misses "<<n<<" projected groups "<<geom<<endl;
}
#endif
