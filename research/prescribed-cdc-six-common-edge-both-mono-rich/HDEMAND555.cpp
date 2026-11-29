#define VTHIN_LIBRARY
#include "VTHIN555.cpp"
struct Sig {W L,R,V;bool operator==(Sig const&)const=default; auto operator<=>(Sig const&)const=default;};
struct HS{size_t operator()(Sig const&x)const{
 return x.L+x.R*0x9e3779b9ull+x.V*0x85ebca6bull;
}};
Sig sig(F f){
 Sig s{};
 each(f,[&](int r){
  unsigned p=r>>4,v=r&15;
  int c=2*(popcount(p)&1)+(1^(popcount(v)&1));
  s.L|=1u<<(8*c+(p&7));s.R|=1u<<(8*c+(v&7));s.V|=1u<<(8*c+((p^v)&7));
 });
 return s;
}
W rs(W w,int p,int ax){
 W s=0;
 for(int c=0;c<4;c++)for(unsigned e=(w>>(8*c))&255;e;e&=e-1){
  unsigned u=countr_zero(e);
  int par=ax==0?c>>1:ax==1?1^(c&1):1^(c>>1)^(c&1);
  u|=(par^(popcount(u)&1))<<3;
  s|=1u<<(8*c+(pm[p][u]&7));
 }
 return s;
}
Sig ps(Sig s,int p){return {rs(s.L,p,0),rs(s.R,p,1),rs(s.V,p,2)};}
uint16_t addColor(W u,W v){
 return LUT[u&255][v&255] | LUT[(u>>8)&255][(v>>16)&255] |
        LUT[(u>>16)&255][(v>>8)&255] | LUT[u>>24][v>>24];
}
int dg[18][18], both[18][18];
unsigned dem(int a,int b){
 a=max({0,a,b-1});b=max({0,b,a-1});
 if(a>4||b>4)return 0;
 return pt(4-a,4-b);
}
void demands(){
 for(int i=0;i<18;i++)for(int j=0;j<18;j++){
  unsigned u=0,v=0;
  eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){
   u|=dem(4-a-c,4-b-d);v|=dem(4-min(a,c),4-min(b,d));
  });});
  dg[i][j]=idC(canonC(u));both[i][j]=idC(canonC(v));
 }
}
C pressure(C a,C b){
 C c;
 for(int m=0;m<16;m++){
   int ma=m>>1,mb=(m&1)|((m>>1)&14);
   int v=m?dg[get(a,ma)][get(b,mb)]:idC(pt(4,4));
   c.a[m]=both[v][dg[get(a,ma|16)][get(b,mb|16)]];
 }
 return c;
}
#ifndef HDEMAND_LIBRARY
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();inits();demands();
 ifstream in(argv[1]);F f;C c;
 unordered_map<Sig,C,HS> sigs;
 vector<int> fix;
 for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][16]==16)fix.push_back(p);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int d;in>>d;c.a[j]=d;}
  if(support(f)!=31||rich(f))continue;
  unordered_set<F,Hash> seen;
  for(int p=0;p<120;p++){
   auto g=tr(f,pl[p]);if(seen.insert(g).second)raise(sigs[sig(g)],cp(c,p));
  }
 }
 struct Row{Sig sig;C c;vector<pair<Sig,C>> v;};
 vector<Row> rows;
 set<Sig> done;
 for(auto [s,c]:sigs){
  if(done.contains(s))continue;
  Row a{s,c,{}};
  for(int p:fix){
   auto v=ps(s,p);
   if(done.insert(v).second) a.v.push_back({v,sigs.at(v)});
  }
  rows.push_back(move(a));
 }
 sort(rows.begin(),rows.end(),[](auto const&a,auto const&b){return a.sig<b.sig;});
 cerr<<"H+V signatures "<<sigs.size()<<" S3 reps "<<rows.size()<<endl;
 map<uint32_t,C> shapes;
 uint64_t all=0,eligible=0,test=0,mis=0;
 unsigned maxH=0,maxV=0;
 for(int i=0;i<rows.size();i++){
  auto const&A=rows[i];
  for(int j=0;j<=i;j++){
   auto const&B=rows[j];all++;
   if(!okShared[get(A.c,16)][get(B.c,16)])continue;
   eligible++;
   for(auto const&[b,c]:B.v){
    test++;
    unsigned H=addColor(A.sig.L,b.R)|addColor(A.sig.R,b.L);
    if(H==65535)continue;
    mis++;
    unsigned V=addColor(A.sig.V,b.V);
    maxH=max(maxH,unsigned(16-popcount(H)));
    maxV=max(maxV,unsigned(16-popcount(V)));
    raise(shapes[((65535^H)<<16)|(65535^V)],pressure(A.c,c));
   }
  }
  if(i%1000==0)cerr<<"i "<<i<<" raw "<<all<<" eligible "<<eligible<<" test "<<test<<" missing H "<<mis<<" joint masks "<<shapes.size()<<endl;
 }
 ofstream out(argv[2]);
 for(auto [k,c]:shapes){
  out<<hex<<k;for(auto x:c.a)out<<" "<<unsigned(x);out<<dec<<endl;
 }
 cerr<<"DONE raw "<<all<<" eligible "<<eligible<<" variants "<<test<<" nonfull "<<mis<<" shapes "<<shapes.size()<<" largest H/V "<<maxH<<"/"<<maxV<<endl;
}

#endif
