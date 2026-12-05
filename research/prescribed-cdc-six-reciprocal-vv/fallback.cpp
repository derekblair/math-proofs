#define STRICT_LIB
#include "strict.cpp"
struct Act {F f;C c;};
array<uint8_t,32> ecut(Act const&v,Act const&t){
 array<uint8_t,32> out{};
 for(int m=0;m<32;m++){
  int vmask=(m>>1),tmask=(m&1)|((m>>2)<<1);
  out[m]=product[get(v.c,vmask)][get(t.c,tmask)];
 }
 return out;
}
int swappedMask(int m){int b=(m^(m>>1))&1;return m^(3*b);}
Wide swappedWide(Wide b){
 Wide c{};
 for(int i=0;i<16;i++)for(U w=b[i];w;w&=w-1){
  int z=i*64+countr_zero(w);
  int s=(z^(z>>2))&3;z^=s|(s<<2);
  c[z>>6]|=1ull<<(z&63);
 }return c;
}
U proj(Wide w,int i){U u=0;for(int j=0;j<16;j++)for(U b=w[j];b;b&=b-1){
 int z=64*j+countr_zero(b);u|=1ull<<(low(z)+32*bitHi(z,i));
}return u;}
U anchor(F v,F t){
 U out=0;int a=cabs(v);
 each(v,[&](int r){if(!(a>>(r>>4)&1))return;
  each(t,[&](int s){int z=colJ[0][0][r]^colJ[1][1][s];out|=1ull<<(low(z)+32*bitHi(z,0));});
 });return out;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initJ();
 auto targetA=End{0x30333,3,1,8,10,13};
 auto targetB=End{0x44c8c800,2,2,5,8,10};
 map<Head,vector<Act>> T,V;ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f))continue;
  set<pair<F,array<uint8_t,16>>> done;
  auto al=cabs(f);
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);auto cg=cp(c,k);int ct=get(cg,1);
   if(!done.insert({g,cg.a}).second)continue;
   uint32_t tlo=0,vlo=0;int ts=0,vs=0;
   auto gl=al?cabs(g):0;
   each(g,[&](int z){
    auto x=colJ[1][1][z],y=colJ[0][0][z];
    tlo|=1u<<low(x);ts|=1<<((z>>4)&1);
    if(gl>>(z>>4)&1){vlo|=1u<<low(y);vs|=1<<((z>>4)&1);}
   });
   if(product[ct][2]==targetA.x||product[ct][2]==targetB.x)T[{tlo,uint8_t(ts),uint8_t(ct)}].push_back({g,cg});
   if(gl&&(product[ct][2]==targetA.y||product[ct][2]==targetB.y))V[{vlo,uint8_t(vs),uint8_t(ct)}].push_back({g,cg});
  }
 }
 int compat[18][18]{};
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){compat[i][j]|=a+c>=4&&b+d>=4;});});
 struct Both{Wide full;array<uint8_t,32>cut;U a;};
 auto lift=[&](End a,char* path){
  ofstream out(path);
  set<tuple<Wide,array<uint8_t,32>,U>>g;
  for(auto const&[t,ts]:T)for(auto const&[v,vs]:V){
   if(t.scalar!=a.a||v.scalar!=a.b||product[t.cut][2]!=a.x||product[v.cut][2]!=a.y||product[t.cut][v.cut]!=a.xy)continue;
   if(xorprod(t.low,v.low)!=a.low)continue;
   for(auto const&f:ts)for(auto const&h:vs){
    if(!g.insert({compileJ(0,1,h.f,f.f),ecut(h,f),anchor(h.f,f.f)}).second)continue;
    for(U w:h.f.b)out<<hex<<w<<' ';
    for(U w:f.f.b)out<<hex<<w<<' ';
    for(auto w:h.c.a)out<<unsigned(w)<<' ';
    for(auto w:f.c.a)out<<unsigned(w)<<' ';
    out<<'\n';
   }
  }
  vector<Both>z;
  for(auto const&[f,h,a]:g)z.push_back({f,h,a});
  return z;
 };
 auto a=lift(targetA,argv[2]),b=lift(targetB,argv[3]);
 cerr<<"endpoint actual quotient sizes "<<a.size()<<" x "<<b.size()<<endl;
 uint64_t robust=0,hit=0,line=0;
 
 for(auto const&s:a)for(auto const&t:b){
  bool can=true;
  for(int m=1;m<32;m++)if(!compat[s.cut[m]][t.cut[swappedMask(m)]]){can=false;break;}
  if(!can)continue;
  ++robust;
  auto tt=swappedWide(t.full);
  bool yes=false;for(int j=0;j<16;j++)yes|=bool(s.full[j]&tt[j]);
  bool projected=(s.a&proj(tt,0))||(t.a&proj(swappedWide(s.full),0));
  if(projected&&!yes)abort(); line+=projected;
  hit+=yes;
 }
 cout<<"one strict-line-miss cohort: compatible upper cut pairs "<<robust<<" / exact physical colour matches "<<hit<<" / one-V-line projection "<<line<<endl;
}
