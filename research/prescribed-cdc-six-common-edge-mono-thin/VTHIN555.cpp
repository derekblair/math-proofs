#define ZERO_H_LIBRARY
#include "zero_h.cpp"
#include <array>
#include <map>
#include <set>

using W=uint32_t;
uint16_t LUT[256][256];
bool okShared[18][18],ok3[18][18][18];
int P3[6][4][8];
W sigV(F const&f){
 W w=0;
 each(f,[&](int r){
  unsigned p=r>>4,v=r&15;
  int c=2*(popcount(p)&1)+(1^(popcount(v)&1));
  w|=1u<<(8*c+((p^v)&7));
 });
 return w;
}
void inits(){
 for(int a=1;a<256;a++)for(int b=1;b<256;b++){
  unsigned x=0;
  for(unsigned i=a;i;i&=i-1)for(unsigned j=b;j;j&=j-1){
   unsigned u=countr_zero(i),v=countr_zero(j);
   x|=1u<<((u<<1)^((v&1)|((v&6)<<1)));
  }
  LUT[a][b]=x;
 }
 for(int a=0;a<18;a++)for(int b=0;b<18;b++){
  int yes=0;
  eachPair(masks[a],[&](int p,int q){eachPair(masks[b],[&](int r,int s){
   yes|=(p+r>=4&&q+s>=3);
   for(int d=0;d<18;d++)eachPair(masks[d],[&](int t,int u){
    ok3[a][b][d]|=(p+r+t>=4&&q+s+u>=4);
   });
  });}); okShared[a][b]=yes;
 }
}
W relsig(W a,int p){
 W y=0;
 for(int c=0;c<4;c++)for(unsigned ca=(a>>(8*c))&255;ca;ca&=ca-1){
  int u=countr_zero(ca),v=0;
  int colpar=(c>>1)^(c&1);
  u|=(1^(popcount(unsigned(u))&1)^colpar)<<3;
  v=pm[p][u]&7;
  y|=1u<<(8*c+v);
 }
 return y;
}
int anchors(F f){return cabs(f);}
bool testCuts(C a,C b,C c){
 for(int m=1;m<32;m++)
  if(!ok3[get(a,m>>1)][get(b,(m&1)|((m>>1)&14))][get(c,m)])return false;
 return true;
}
#ifndef VTHIN_LIBRARY
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();inits();
 ifstream in(argv[1]);ofstream out(argv[2]);F f;C c;
 unordered_map<W,C> Csig;
 map<unsigned,C> Cspecial;
 vector<int> fix;
 for(int i=0;i<120;i++)if(pm[i][1]==1&&pm[i][16]==16)fix.push_back(i);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int d;in>>d;c.a[j]=d;}
  if(support(f)!=31)continue;
  if(rich(f)==0){
   unordered_set<F,Hash> seen;
   for(int p=0;p<120;p++){
    auto fr=tr(f,pl[p]);if(!seen.insert(fr).second)continue;
    raise(Csig[sigV(fr)],cp(c,p));
   }
  }else if(!hats(f)&&anchors(f)){
   unordered_set<F,Hash> seen;
   for(int p=0;p<120;p++){
    auto fr=tr(f,pl[p]);if(!seen.insert(fr).second)continue;
    raise(Cspecial[anchors(fr)],cp(c,p));
   }
  }
 }
 struct Node{W a;C c;vector<pair<W,C>> B;};
 vector<Node> rows;
 set<W> done;
 for(auto [w,c]:Csig){
  if(done.contains(w))continue;
  Node x{w,c,{}};
  for(int p:fix){
   W v=relsig(w,p);
   if(done.insert(v).second)x.B.push_back({v,Csig.at(v)});
  }
  rows.push_back(move(x));
 }
 sort(rows.begin(),rows.end(),[](auto const&a,auto const&b){return a.a<b.a;});
 cerr<<"literal thin scalar signatures "<<Csig.size()<<" orientation reps "<<rows.size()<<" V anchored profiles "<<Cspecial.size()<<endl;
 vector<C*> ix(65536);
 for(auto&[z,c]:Cspecial)ix[z]=&c;
 uint64_t pairs=0,eligible=0,test=0,notFull=0,anchFit=0,ghost=0;
 auto one=[](unsigned u,unsigned v){
  return LUT[u&255][v&255] | LUT[u>>8&255][v>>16&255] | LUT[u>>16&255][v>>8&255] | LUT[u>>24][v>>24];
 };
 for(int i=0;i<rows.size();i++){
  auto const&A=rows[i];
  for(int j=0;j<=i;j++){
   auto const&B=rows[j];pairs++;
   if(!okShared[get(A.c,16)][get(B.c,16)])continue;
   eligible++;
   for(auto const&[v,c]:B.B){
    ++test;
    int hit=one(A.a,v);
    if(hit==65535)continue;
    notFull++;
    unsigned miss=65535^hit;
    for(unsigned z=miss;z;z=(z-1)&miss){
     if(!ix[z])continue;
     anchFit++;
     if(!testCuts(A.c,c,*ix[z]))continue;
     ++ghost;
     if(true)
      out<<hex<<A.a<<" "<<v<<" "<<z<<" "<<hit<<endl;
    }
   }
  }
  if(i%500==0)cerr<<"i "<<i<<" pairs "<<pairs<<" eligible "<<eligible<<" relative "<<test<<" nonfull "<<notFull<<" anchor fits "<<anchFit<<" possible "<<ghost<<endl;
 }
 cerr<<"DONE pairs "<<pairs<<" eligible "<<eligible<<" relative "<<test<<" nonfull "<<notFull<<" anchor fits "<<anchFit<<" possible "<<ghost<<endl;
}

#endif
