#define VV555_LIBRARY
#include "VV555.cpp"
#include <numeric>

struct VT{Sl f;C c;uint8_t cut,v;};
struct Node{Sl must{};int s,e,l=-1,r=-1,bit=-1;uint8_t cut=0;};
struct ThinC{F f;C c;array<uint8_t,2> misses;vector<array<uint8_t,3>> opt;uint8_t x,y,misvv;};
struct HT{F f;C c;Sl s;Sh shifted;uint8_t h,cx,alsoV;};
vector<VT> V;
vector<Node> N;
vector<ThinC> thinC;
vector<HT> H;
int order[256],roots[16];
Sl vlines[16];
bool subset(Sl const& a,Sl const& b){
 return !(a.a[0]&~b.a[0])&&!(a.a[1]&~b.a[1])&&!(a.a[2]&~b.a[2])&&!(a.a[3]&~b.a[3]);
}
int build(int s,int e){
 Node n{{{~U(0),~U(0),~U(0),~U(0)}},s,e};
 Sl any;
 for(int i=s;i<e;i++){
  n.cut=max(n.cut,V[i].cut);
  for(int j=0;j<4;j++){any.a[j]|=V[i].f.a[j];n.must.a[j]&=V[i].f.a[j];}
 }
 int k=N.size();N.push_back(n);
 if(e-s<=16)return k;
 int j=-1;
 for(int i:order)if((any.a[i>>6]^n.must.a[i>>6])>>(i&63)&1){j=i;break;}
 if(j<0)return k;
 int m=partition(V.begin()+s,V.begin()+e,[&](auto const&t){return !(t.f.a[j>>6]>>(j&63)&1);})-V.begin();
 if(s==m||e==m)abort();
 N[k].bit=j;N[k].l=build(s,m);N[k].r=build(m,e);
 return k;
}
bool fullCuts(C a,C b,C c){
 for(int m=1;m<32;m++){
  int t=(m>>4)|((m&14)<<1);
  bool yes=false;
  eachPair(masks[get(a,m)],[&](int x,int X){eachPair(masks[get(b,m&15)],[&](int y,int Y){
   eachPair(masks[get(c,t)],[&](int z,int Z){yes|=x+y+z>=4&&X+Y+Z>=4;});
  });});
  if(!yes)return false;
 }
 return true;
}
uint64_t visited=0,tries=0,masksH=0,possible=0,comp=0,call=0;
ofstream out;
void query(int k,int need,Sl const& m,HT const&a,ThinC const&c){
 auto const &n=N[k];visited++;
 if(n.cut<need||!subset(n.must,m))return;
 if(n.bit<0){
  for(int j=n.s;j<n.e;j++){
   auto const& b=V[j];tries++;
   if(b.cut<need||!subset(b.f,m))continue;
   comp++;
   if(!fullCuts(a.c,b.c,c.c))continue;
   possible++;
   if(possible<=1000){
    for(U x:a.f.b)out<<hex<<x<<" ";for(U x:c.f.b)out<<hex<<x<<" ";
    for(U x:b.f.a)out<<hex<<x<<" ";out<<dec<<a.h<<" "<<a.alsoV<<endl;
   }
  }
 }else{
  query(n.l,need,m,a,c);
  if(m.a[n.bit>>6]>>(n.bit&63)&1)query(n.r,need,m,a,c);
 }
}
int main(int argc,char**argv){
 if(argc<4||argc>5)return 2;
 init();initC();
 ifstream in(argv[1]),hf(argv[2]);out.open(argv[3]);
 F f;C c;size_t hist[256]{};
 const int palette[4]={0,3,1,2};
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int u;in>>u;c.a[i]=u;}
  if(!hats(f)&&cabs(f)&&support(f)==31){
   unordered_set<F,Hash> seen;
   for(int p=0;p<120;p++){
    auto g=tr(f,pl[p]);if(!seen.insert(g).second)continue;
    auto sl=makeSl(g,1);C d=cp(c,p);int j=countr_zero(unsigned(cabs(g)));
    V.push_back({sl,d,uint8_t(ub(get(d,16))),uint8_t(j)});
    for(int k=0;k<4;k++)for(U x=sl.a[k];x;x&=x-1)hist[64*k+countr_zero(x)]++;
   }
  }
  if(!rich(f)&&support(f)==31){
   unordered_set<F,Hash> seen;
   for(int p=0;p<120;p++){
    auto g=tr(f,pl[p]);if(!seen.insert(g).second)continue;
    unsigned G=0,VV=0;
    each(g,[&](int z){int p=z>>4,v=z&15;G|=1u<<((p&1)+2*((p^v)>>1&1));VV|=1u<<((v&1)+2*((p^v)>>1&1));});
    if(G==15)continue;
    auto d=cp(c,p);
    ThinC s{g,d,{}, {},uint8_t(ub(get(d,1))),uint8_t(ub(get(d,2))),uint8_t(!(VV&1))};
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)if(!(G>>(i+2*j)&1))s.misses[i]|=1<<j;
    each(g,[&](int z){
     int p=z>>4,v=z&15,z4[4];
     for(int j=0;j<4;j++)z4[j]=palette[2*(p>>j&1)+(v>>j&1)];
     s.opt.push_back({uint8_t(z4[0]),uint8_t(z4[1]),uint8_t(z4[2]+4*z4[3])});
    });
    thinC.push_back(move(s));
   }
  }
 }
 unsigned h,vv;
 vector<int> fix;int select[5]{};
 for(int p=0;p<120;p++){
  if(pm[p][1]!=16)continue;
  for(int u=1;u<5;u++)if(pm[p][1<<u]==1)select[u]=p;
 }
 for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][16]==16)fix.push_back(p);
 while(hf>>dec>>h>>vv>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int r;hf>>r;c.a[i]=r;}
  if(ub(get(c,1))<2)continue;
  unordered_set<F,Hash> seen;
  for(int i=1;i<5;i++){
   int p=select[i];auto g=tr(f,pl[p]);if(seen.contains(g))continue;
   for(int j:fix)seen.insert(tr(g,pl[j]));
   C d=cp(c,p);auto sl=makeSl(g,0);
   H.push_back({g,d,sl,prepare(sl),uint8_t(h),uint8_t(ub(get(d,16))),uint8_t(vv)});
  }
 }
 cerr<<"H family orientations "<<H.size()<<" V literals "<<V.size()<<" thin mark-pair variants "<<thinC.size()<<endl;
 sort(V.begin(),V.end(),[](auto const&a,auto const&b){return a.v<b.v;});
 iota(order,order+256,0);
 sort(order,order+256,[&](int a,int b){
  return min(hist[a],V.size()-hist[a])>min(hist[b],V.size()-hist[b]);
 });
 fill(roots,roots+16,-1);
 for(int i=0;i<16;i++){
  F g;for(int j=0;j<16;j++)g.set(16*i+j);
  vlines[i]=makeSl(g,1);
 }
 for(int i=0;i<V.size();){
  int j=i+1,a=V[i].v;while(j<V.size()&&V[j].v==a)j++;
  roots[a]=build(i,j);i=j;
 }
 int n=argc==5?min((int)H.size(),atoi(argv[4])):H.size();
 for(int i=0;i<n;i++){
  auto const&a=H[i];
  for(auto const& g:thinC){
   int allowed=g.misses[a.h];if(!allowed||a.cx+g.x<4||(a.alsoV&&!g.misvv))continue;
   call++;
   Sl m{{~U(0),~U(0),~U(0),~U(0)}};
   for(auto [x,y,t]:g.opt)m.a[y]&=~a.shifted[x][t];
   int need=4-g.y;bool nonempty=false;
   for(int p=0;p<16;p++){
    int b=popcount(unsigned(p))&1;
    if(roots[p]>=0&&(allowed>>b&1)&&subset(vlines[p],m)){nonempty=true;query(roots[p],need,m,a,g);}
   }
   masksH+=nonempty;
  }
  if(i%100==0)cerr<<"H "<<i<<" input pairs "<<call<<" mask permits V "<<masksH<<" visited "<<visited<<" profiles "<<tries<<" disj "<<comp<<" possible "<<possible<<endl;
 }
 cerr<<"DONE H "<<n<<" input pairs "<<call<<" mask permits V "<<masksH<<" visited "<<visited<<" profiles "<<tries<<" disj "<<comp<<" possible "<<possible<<endl;
}
