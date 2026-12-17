#define J_DUAL_GHOSTS_LIB
#include "ONE-H-DUAL-ANCHOR-GHOSTS.cpp"
using WIDE=array<U,16>;
int col6[6][2][256],tau6[1024];
void init6(){
 const int pal[2][4]={{0,2,1,3},{0,3,1,2}},sw[4]={0,1,3,2};
 for(int m=0;m<6;m++)for(int t=0;t<2;t++)for(int z=0;z<256;z++){
  int k=0,p=z>>4,v=z&15,sum=1,w=0;
  for(int j=0;j<6;j++)if(j!=m){
   int q=k<4?2*(p>>k&1)+(v>>k&1):sum;
   if(k<4)sum^=q;++k;
   if(j<5)w|=pal[t][q]<<(2*j);
  }
  col6[m][t][z]=w;
 }
 for(int z=0;z<1024;z++)for(int j=0;j<5;j++)tau6[z]|=sw[z>>(2*j)&3]<<(2*j);
}
WIDE opponent(int i,int j,F a,F b){
 WIDE w{};
 each(a,[&](int u){each(b,[&](int v){int z=col6[i][0][u]^col6[j][1][v],q=tau6[z];
   w[z>>6]|=1ull<<(z&63);w[q>>6]|=1ull<<(q&63);
 });});
 return w;
}
F inverseFull(WIDE const&w,F u){
 F f;
 for(int p=0;p<256;p++){
  int a=col6[0][0][p],b=col6[0][0][tau[p]];bool bad=false;
  each(u,[&](int v){
   int k=col6[1][1][v],i=a^k,j=b^k;
   bad|=(w[i>>6]>>(i&63)&1)||(w[j>>6]>>(j&63)&1);
  });
  if(!bad)f.set(p);
 }
 return f;
}
Z extprom(F f){
 uint16_t p=0,x0=0,x1=0;
 for(int t=0;t<16;t++){
  auto v=row(f,t);if((v&0x5555)&&(v&0xaaaa))p|=1<<t;
  if(t&1)x1|=v;else x0|=v;
 }
 return {p,uint16_t(((x0|x1)&0xaaaa)|(x0&x1))};
}
struct G{int i,j;Z a,b,u;U32 bad;};
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();init6();initAg();
 int i,j;unsigned a,b,c,d,e,f;U32 mask;
 ifstream in(argv[2]);vector<G> tests;map<Z,map<F,C>>W,U0;
 while(in>>dec>>i>>j>>hex>>a>>b>>c>>d>>e>>f>>mask){
  G row{i,j,{a,b},{c,d},{e,f},mask};
  tests.push_back(row);W[row.a];W[row.b];U0[row.u];
 }
 cerr<<"projected candidates "<<tests.size()<<" W signatures "<<W.size()<<" U signatures "<<U0.size()<<endl;
 ifstream src(argv[1]);F srcf;C cv;
 while(src>>hex>>srcf.b[0]>>srcf.b[1]>>srcf.b[2]>>srcf.b[3]){
  for(int m=0;m<16;m++){int a;src>>a;cv.a[m]=a;}
  if(rich(srcf)||support(srcf)!=31)continue;
  for(int p=0;p<120;p++){
   auto f=tr(srcf,pl[p]);auto z=project(f);
   auto i=W.find(z),j=U0.find({z.first&0xaaaa,z.second&0xaaaa});
   if(i==W.end()&&j==U0.end())continue;
   auto C1=cp(cv,p);
   if(i!=W.end())raise(i->second[f],C1);
   if(j!=U0.end())raise(j->second[f],C1);
  }
 }
 map<F,C> targets;uint64_t raw=0,exchange=0,color=0,cuts=0;
 for(auto t:tests){
  auto lo=plus32(trans(t.i,t.a.first),trans(t.j,t.b.second))|
          plus32(trans(t.i,t.a.second),trans(t.j,t.b.first));
  auto hi=plus32(trans(t.i,t.a.second),trans(t.j,t.b.second));
  for(auto const&[a,A]:W[t.a])for(auto const&[b,B]:W[t.b]){
   auto op=opponent(t.i,t.j,a,b);
   for(auto const&[u,C1]:U0[t.u]){
    ++raw;
    cout<<dec<<t.i<<" "<<t.j<<hex;
    for(auto K:{a,b,u})for(U z:K.b)cout<<" "<<z;
    cout<<"\n";
    auto [p,v]=extprom(u);
    U32 bad=0x55555555u&~(plus32(lo,trans(1,p))|plus32(hi,trans(1,v)));
    if(!bad)continue;++exchange;
    if(bad&~t.bad)abort();
    auto f=inverseFull(op,u);int h=hats(f);if(!h)continue;++color;
    for(unsigned j=h;j;j&=j-1)if(!(bad>>(2*countr_zero(j))&1))abort();
    auto d=makeReq(A,B,C1,t.i,t.j);
    if(any_of(d.a.begin(),d.a.end(),[](int z){return !z;}))continue;
    ++cuts;raise(targets[f],d);
   }
  }
 }
 ofstream out(argv[3]);
 for(auto const&[f,c]:targets){out<<hex;for(U x:f.b)out<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
 cerr<<"DONE literal triples "<<raw<<" after exchange "<<exchange<<" H in inverse "<<color<<" paired caps "<<cuts<<" targets "<<targets.size()<<endl;
}
