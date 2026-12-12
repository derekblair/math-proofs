#define HDEMAND_LIBRARY
#include "HDEMAND555.cpp"

using U16=uint16_t;
struct Exact{F f;C c;array<U16,16>A,B;vector<int> a,b;};
struct Ghost{uint16_t H,V;C upper;};
unordered_map<W,vector<Ghost>> cases;
array<array<U16,65536>,16>S4;
bool okD[18][18];
int cpCode[256],place[6][1024];
void initMore(){
 for(int d=0;d<16;d++)for(unsigned x=1;x<65536;x++)
  S4[d][x]=S4[d][x&(x-1)]|uint16_t(1<<(d^countr_zero(x)));
 for(int m=0;m<256;m++){
  int p=0,v=0;
  for(int i=0;i<4;i++){
   int t=m>>(2*i)&3;p|=((t>>1)^(t&1))<<i;v|=(t>>1)<<i;
  }
  cpCode[m]=16*p+v;
 }
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)
  eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){okD[i][j]|=(a+c>=4&&b+d>=4);});});
 array<int,3>p{1,2,3};int k=0;
 do{
  for(int z=0;z<1024;z++)for(int i=0;i<5;i++){
   int a=z>>(2*i)&3;if(a)place[k][z]|=p[a-1]<<(2*i);
  }
  k++;
 }while(next_permutation(p.begin(),p.end()));
}
bool fits(C const&a,C const&r){
 for(int i=0;i<16;i++)if(!okD[a.a[i]][r.a[i]])return false;
 return true;
}
Exact realize(F f,C c){
 Exact E{f,c,{},{},{},{}};
 each(f,[&](int z){
  unsigned p=z>>4,v=z&15;
  int x[5],y[5];
  p|=(popcount(p)&1)<<4;v|=(1^(popcount(v)&1))<<4;
  for(int i=0;i<5;i++){
   x[i]=2*(p>>i&1)+(v>>i&1);y[i]=x[i]==1?2:x[i]==2?1:x[i];
  }
  E.A[4*x[4]+x[0]]|=1u<<(x[1]+4*x[2]);E.B[4*y[4]+y[0]]|=1u<<(y[1]+4*y[2]);
  E.a.push_back(4*x[0]+16*x[1]+64*x[2]+256*x[3]);
  E.b.push_back(y[0]+16*y[1]+64*y[2]+256*y[3]);
 });
 return E;
}
U16 sum4(U16 a,U16 b){
 if(popcount(a)+popcount(b)>16)return 65535;
 if(popcount(a)>popcount(b))swap(a,b);
 U16 x=0;
 for(;a&&x!=65535;a&=a-1)x|=S4[countr_zero(a)][b];
 return x;
}
F noMatch(Exact const&A,Exact const&B){
 F f,g;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++){
  unsigned m=0;
  for(int c=0;c<4&&m!=65535;c++)m|=sum4(A.A[4*c+b],B.B[4*c+a]);
  for(U16 v=65535^m;v;v&=v-1)f.set(cpCode[a+4*b+16*countr_zero(v)]);
 }
 g=tr(f,tau);for(int i=0;i<4;i++)f.b[i]&=g.b[i];
 return f;
}
struct Big{
 array<U,16>b{};
 int cnt() const {int r=0;for(U a:b)r+=popcount(a);return r;}
 void set(int z){b[z>>6]|=1ull<<(z&63);}
 bool has(int z)const{return b[z>>6]>>(z&63)&1;}
 void join(Big const&x){for(int i=0;i<16;i++)b[i]|=x.b[i];}
};
U sh64(U n,int z){
 if(z&1)n=((n&0x5555555555555555ull)<<1)|((n>>1)&0x5555555555555555ull);
 if(z&2)n=((n&0x3333333333333333ull)<<2)|((n>>2)&0x3333333333333333ull);
 if(z&4)n=((n&0x0f0f0f0f0f0f0f0full)<<4)|((n>>4)&0x0f0f0f0f0f0f0f0full);
 if(z&8)n=((n&0x00ff00ff00ff00ffull)<<8)|((n>>8)&0x00ff00ff00ff00ffull);
 if(z&16)n=((n&0x0000ffff0000ffffull)<<16)|((n>>16)&0x0000ffff0000ffffull);
 if(z&32)n=(n<<32)|(n>>32);
 return n;
}
void mix(Big&b,Big const&a,int z){
 for(int i=0;i<16;i++)b.b[i^(z>>6)]|=sh64(a.b[i],z&63);
}
bool relative(F const&m,Exact const&A,Exact const&B){
 Big ab,all,pal;
 for(int a:A.a)for(int b:B.b)ab.set(a^b);
 each(m,[&](int z){
  unsigned p=z>>4,v=z&15;
  p|=(popcount(p)&1)<<4;v|=(1^(popcount(v)&1))<<4;
  int q=0;
  for(int i=0;i<5;i++)q|=(3*(v>>i&1)^(p>>i&1))<<(2*i);
  mix(all,ab,q);
 });
 if(all.cnt()>=1021)return true;
 for(int i=0;i<16;i++)for(U x=all.b[i];x;x&=x-1){
  int z=64*i+countr_zero(x);
  for(int p=0;p<6;p++)pal.set(place[p][z]);
 }
 if(pal.cnt()>=1021)return true;
 vector<int> missing;for(int z=0;z<1024;z++)if(!pal.has(z))missing.push_back(z);
 for(int i=0;i<5;i++)for(int j=i+1;j<6;j++){
  int x=(1<<(2*i))|(j==5?0:1<<(2*j));
  for(int z:missing)if(!pal.has(z^x)&&!pal.has(z^(x<<1))&&!pal.has(z^(x*3)))return false;
 }
 return true;
}
#ifndef HTARGET_LIBRARY
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();inits();demands();initMore();
 ifstream g(argv[2]);unsigned z,k;
 while(g>>hex>>z>>k){
  Ghost w{uint16_t(k>>16),uint16_t(k),{}};
  for(int i=0;i<16;i++){int x;g>>x;}
  for(int i=0;i<16;i++){int x;g>>x;w.upper.a[i]=x;}
  int a;g>>a;cases[z].push_back(w);
 }
 cerr<<"active relaxed anchor cases "<<cases.size()<<endl;
 ifstream in(argv[1]);F f;C c;
 struct Cohort{C cap;vector<Exact> literal;};
 unordered_map<Sig,Cohort,HS> data;
 vector<int> fix;
 for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][16]==16)fix.push_back(p);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int d;in>>d;c.a[i]=d;}
  if(support(f)!=31||rich(f))continue;
  unordered_set<F,Hash> seen;
  for(int p=0;p<120;p++){
   auto h=tr(f,pl[p]);if(!seen.insert(h).second)continue;
   auto s=sig(h);auto cc=cp(c,p);
   auto &d=data[s];raise(d.cap,cc);d.literal.push_back(realize(h,cc));
  }
 }
 struct Row{Sig s;Cohort* a;vector<pair<Sig,Cohort*>> oo;};
 vector<Row> rows;
 set<Sig> done;
 for(auto &[s,c]:data){
  if(done.contains(s))continue;
  Row tmp{s,&c,{}};
  for(int p:fix){
   auto y=ps(s,p);
   if(done.insert(y).second)tmp.oo.push_back({y,&data.at(y)});
  }
  rows.push_back(move(tmp));
 }
 sort(rows.begin(),rows.end(),[](auto const&a,auto const&b){return a.s<b.s;});
 unordered_map<F,C,Hash> roots;
 uint64_t coarse=0,literal=0,passCut=0,passSelf=0,actual=0;
 for(int i=0;i<rows.size();i++){
  auto const&A=rows[i];auto const&qa=*A.a;
  for(int j=0;j<=i;j++){
   auto const&B=rows[j];
   if(!okShared[get(qa.cap,16)][get(B.a->cap,16)])continue;
   for(auto [b,qb]:B.oo){
    unsigned H=addColor(A.s.L,b.R)|addColor(A.s.R,b.L);if(H==65535)continue;
    unsigned V=addColor(A.s.V,b.V),key=((65535^H)<<16)|(65535^V);
    auto cc=cases.find(key);if(cc==cases.end())continue;
    coarse++;
    auto cap=pressure(qa.cap,qb->cap);
    if(none_of(cc->second.begin(),cc->second.end(),[&](auto const&x){return fits(x.upper,cap);}))continue;
    for(auto const&x:qa.literal)for(auto const&y:qb->literal){
     literal++;
     if(!okShared[get(x.c,16)][get(y.c,16)])continue;
     auto req=pressure(x.c,y.c);
     if(none_of(cc->second.begin(),cc->second.end(),[&](auto const&a){return fits(a.upper,req);}))continue;
     passCut++;
     F m=noMatch(x,y);int h=hats(m),v=cabs(m);
     if(none_of(cc->second.begin(),cc->second.end(),[&](auto const&a){
       return !(a.H&~h)&&!(a.V&~v)&&fits(a.upper,req);
     }))continue;
     passSelf++;
     if(!relative(m,x,y))continue;
     actual++;raise(roots[m],req);
    }
   }
  }
  if(i%1000==0)cerr<<"i "<<i<<" coarse "<<coarse<<" literal "<<literal<<" cut "<<passCut<<" axes "<<passSelf<<" relative "<<actual<<" roots "<<roots.size()<<endl;
 }
 ofstream out(argv[3]);
 for(auto [f,c]:roots){
  for(U x:f.b)out<<hex<<x<<" ";for(auto v:c.a)out<<unsigned(v)<<" ";
  out<<endl;
 }
 cerr<<"DONE coarse "<<coarse<<" literal "<<literal<<" cut "<<passCut<<" axes "<<passSelf<<" relative "<<actual<<" roots "<<roots.size()<<endl;
}

#endif
