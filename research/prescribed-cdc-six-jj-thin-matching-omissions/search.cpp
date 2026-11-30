#include "helpers.cpp"
#include <unordered_set>
#include <tuple>
int Sg[4]{0,3,2,1};
int sc[64],perm64[2][24][64];
struct Arm{F f;int c;array<U,4> slice,sslice;};
vector<Arm> pool;
struct PairSig{U d,e;uint8_t a,c;bool operator==(PairSig const&)const=default;auto operator<=>(PairSig const&)const=default;};
struct PH{size_t operator()(PairSig const&a)const{return a.d*0x9e3779b97f4a7c15ull ^(a.e+0xace89873333ull) ^ (a.a<<16) ^ (a.c<<24);}};
U map64(U w,int* p){U z=0;for(;w;w&=w-1)z|=1ull<<p[countr_zero(w)];return z;}
U moveXor(U w,int d){
  if(d&1)w=((w&0x5555555555555555ull)<<1)|((w>>1)&0x5555555555555555ull);
  if(d&2)w=((w&0x3333333333333333ull)<<2)|((w>>2)&0x3333333333333333ull);
  if(d&4)w=((w&0x0f0f0f0f0f0f0f0full)<<4)|((w>>4)&0x0f0f0f0f0f0f0f0full);
  if(d&8)w=((w&0x00ff00ff00ff00ffull)<<8)|((w>>8)&0x00ff00ff00ff00ffull);
  if(d&16)w=((w&0x0000ffff0000ffffull)<<16)|((w>>16)&0x0000ffff0000ffffull);
  if(d&32)w=(w<<32)|(w>>32);return w;
}
U mul(U a,U b){
 if(!a||!b)return 0;
 if(popcount(a)+popcount(b)>64)return ~0ull;
 if(popcount(a)>popcount(b))swap(a,b);
 U z=0;for(;a;a&=a-1)z|=moveXor(b,countr_zero(a));return z;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();
 vector<int> fix;
 for(int p=0;p<120;p++)if(pm[p][1]==1)fix.push_back(p); // S4 on the common labels
 if(fix.size()!=24)abort();
 for(int z=0;z<64;z++){
  int q[4]{z&3,z>>2&3,z>>4&3,0};q[3]=q[0]^q[1]^q[2];
  for(int i=0;i<3;i++)sc[z]|=Sg[q[i]]<<(2*i);
  for(int r=0;r<24;r++)for(int i=0;i<4;i++){
   int j=countr_zero(unsigned(pm[fix[r]][2<<i]))-1;
   if(j<3){perm64[0][r][z]|=q[i]<<(2*j);perm64[1][r][z]|=(q[i]^(i==3?2:0))<<(2*j);}
  }
 }
 ifstream f(argv[1]);uint64_t n=0;int sz;
 vector<size_t> root;
 while(f>>sz){
  Arm a{};for(U&w:a.f.b)f>>hex>>w;int t,u;f>>dec>>a.c>>t>>u;
  if(a.f.size()!=sz)abort();
  bool norm=true;for(int q:fix)if(tr(a.f,pl[q])<a.f){norm=false;break;}
  if(norm)root.push_back(pool.size());
  each(a.f,[&](int z){
   int p=z>>4,v=z&15,code=0;
   for(int i=1;i<4;i++)code|=(2*(p>>i&1)+(v>>i&1))<<(2*i-2);
   int x=2*(p&1)+(v&1);
   a.slice[x]|=1ull<<code;a.sslice[Sg[x]]|=1ull<<sc[code];
  });
  pool.push_back(a);
 }
 cerr<<"all lower arm "<<pool.size()<<", residual-orbit representatives "<<root.size()<<endl;
 int co[18][18]{};
 for(int i=1;i<18;i++)for(int j=1;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){co[i][j]|=a+c>=4&&b+d>=4;});});
 unordered_set<PairSig,PH> P;
 for(auto i:root){auto const&a=pool[i];for(auto const&b:pool){
  if(!co[product[a.c][2]][product[b.c][2]])continue;
  ++n;
  PairSig z{0,0,uint8_t(a.c),uint8_t(b.c)};
  for(int i=0;i<4;i++){
   z.d|=mul(a.slice[i],b.slice[i]);
   z.e|=mul(a.slice[i],b.sslice[i]);
  }
  if(z.d!=~0ull||z.e!=~0ull)P.insert(z); // both full can always be matched if opposite offers anything
 }}
 cerr<<"per-arm-cut pair representatives "<<n<<", non-double-full "<<P.size()<<endl;
 // Keep all normalized pair signatures incl. full masks via full singleton-stub cap; no
 // missing zero cases are assumed: catalogue verifies each private matching projection nonempty.
 uint64_t empty=0;for(auto u:P)empty+=!u.d||!u.e;
 cerr<<"code signatures with at least one empty orientation "<<empty<<endl;
 if(empty) {cerr<<"Need retain double-full pairs when opposite can have empty code."<<endl;return 7;}
 unordered_set<PairSig,PH> PT;
 for(auto q:P)for(int j=0;j<24;j++)PT.insert({map64(map64(q.d,sc),perm64[0][j]),map64(map64(q.e,sc),perm64[1][j]),q.a,q.c});
 cerr<<"right literal pair signatures "<<PT.size()<<endl;
 vector<PairSig> bucket[65][65];
 uint64_t Lcap[18][18]{},Rcap[18][18]{};
 for(auto x:P)++Lcap[x.a][x.c];
 for(auto y:PT){bucket[popcount(y.d)][popcount(y.e)].push_back(y);++Rcap[y.a][y.c];}
 n=0;
 for(int a=1;a<18;a++)for(int b=1;b<18;b++)for(int c=1;c<18;c++)for(int d=1;d<18;d++)
  if(co[product[a][c]][product[b][d]])n+=Lcap[a][b]*Rcap[c][d];
 uint64_t fail=0,small=0;
 for(auto x:P)for(int a=1;a<=64-popcount(x.d);a++)for(int b=1;b<=64-popcount(x.e);b++)for(auto y:bucket[a][b]){
  if((x.d&y.d)||(x.e&y.e))continue;
  if(!co[product[x.a][y.a]][product[x.c][y.c]])continue;
  if(fail++<40)cout<<hex<<x.d<<" "<<x.e<<" "<<y.d<<" "<<y.e<<dec<<" caps "<<int(x.a)<<" "<<int(x.c)<<" "<<int(y.a)<<" "<<int(y.c)<<endl;
 }
 cout<<"pair-sum 64-bit three-cut tests "<<n<<" misses "<<fail<<endl;
}
