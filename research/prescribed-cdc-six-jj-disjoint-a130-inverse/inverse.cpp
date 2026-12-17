#include "helpers.cpp"
#include <sstream>
int sig[4]{0,3,2,1},sigma64[64];
U mask1[3],mask3[3];
U twist(U a,int d){
 if(d&1)a=((a&0x5555555555555555ull)<<1)|((a>>1)&0x5555555555555555ull);
 if(d&2)a=((a&0x3333333333333333ull)<<2)|((a>>2)&0x3333333333333333ull);
 if(d&4)a=((a&0x0f0f0f0f0f0f0f0full)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0full);
 if(d&8)a=((a&0x00ff00ff00ff00ffull)<<8)|((a>>8)&0x00ff00ff00ff00ffull);
 if(d&16)a=((a&0x0000ffff0000ffffull)<<16)|((a>>16)&0x0000ffff0000ffffull);
 if(d&32)a=(a<<32)|(a>>32);return a;
}
U xorSum(U a,U b){
 if(!a||!b)return 0;
 if(popcount(a)+popcount(b)>64)return ~0ull;
 if(popcount(a)>popcount(b))swap(a,b);
 U r=0;for(;a;a&=a-1){r|=twist(b,countr_zero(a));if(r==~0ull)break;}
 return r;
}
U sigmaWord(U a){
 for(int k=0;k<3;k++){
  int shift=2<<(2*k);U u=mask1[k],v=mask3[k];
  a=(a&~(u|v))|((a&u)<<shift)|((a&v)>>shift);
 }
 return a;
}
int val(int b,int m){return 2*(b>>(4+m)&1)+(b>>m&1);}
struct EndpointAtom{array<U,4> r,s;};
EndpointAtom atom(F f){
 EndpointAtom z{};
 each(f,[&](int b){
  int x=val(b,2),w=val(b,0)|(val(b,1)<<2)|(val(b,3)<<4);
  z.r[x]|=1ull<<w;z.s[sig[x]]|=1ull<<sigma64[w];
 });
 return z;
}
uint16_t take1(U a,int c){
 a>>=4*c;
 return (a&15)|((a>>12)&240)|((a>>24)&3840)|((a>>36)&61440);
}
void compute(EndpointAtom const&C,EndpointAtom const&D,F*q){
 U a[16];for(int x=0;x<4;x++)for(int y=0;y<4;y++)a[x+4*y]=xorSum(C.r[y],D.s[x]);
 for(int x=0;x<4;x++)for(int y=0;y<4;y++){
  U z=a[x+4*y]|sigmaWord(a[sig[x]+4*sig[y]]);
  int slot=x+4*y;for(int k=0;k<4;k++)q[k].b[slot>>2]|=U(take1(z,k))<<((slot&3)*16);
 }
}
bool sub(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
int codeBPrime(int b){return sig[val(b,0)]|sig[val(b,3)]<<2|sig[val(b,1)]<<4|sig[val(b,2)]<<6;}
F invert_for_B(F f){F out;for(int b=0;b<256;b++)if(f.has(codeBPrime(b)))out.set(b);return out;}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initJ();
 vector<F>X;vector<EndpointAtom>S;F f;ifstream in(argv[1]);
 for(int z=0;z<64;z++)for(int j=0;j<3;j++){
  int a=z>>(2*j)&3;
  sigma64[z]|=sig[a]<<(2*j);
  if(a==1)mask1[j]|=1ull<<z;
  if(a==3)mask3[j]|=1ull<<z;
 }
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){X.push_back(f);S.push_back(atom(f));}
 if(X.size()!=17595)return 3;
 string row;ifstream d(argv[2]);int a;d>>a;getline(d,row);
 vector<int>B,C,D;for(auto p:{&B,&C,&D}){
  getline(d,row);int j;istringstream r(row);while(r>>j)p->push_back(j);
 }
 int k=(D.size()+63)/64;vector<U> left(C.size()*k);
 ifstream mask(argv[3],ios::binary);if(!mask.read(reinterpret_cast<char*>(left.data()),left.size()*sizeof(U)))return 5;
 if(mask.get()!=EOF)return 6;
 vector<pair<int,int>> A;
 each(X[a],[&](int z){A.push_back({val(z,0),(val(z,3)<<2)|(val(z,1)<<4)|(val(z,2)<<6)});});
 if(A.size()!=16)return 4;
 F support[5][4];
 for(int z=0;z<256;z++)for(int k=0;k<5;k++){
  int x=k<4?val(z,k):2*(popcount(unsigned(z>>4))&1)+1-(popcount(unsigned(z&15))&1);
  support[k][x].set(z);
 }
 for(int b:B){
  if(X[b].size()<16||tr(X[b],tau)!=X[b])return 7;
  for(int j=0;j<5;j++)for(int c:{2,3}){
   bool ok=false;for(int k=0;k<4;k++)ok|=bool(X[b].b[k]&support[j][c].b[k]);
   if(!ok)return 8;
  }
 }
 uint64_t number=0,raw=0,full_=0,density=0,strict=0,live=0,pilot=0;
 for(int c=0;c<C.size();c++)for(int d=0;d<D.size();d++){
  ++number;
  bool needed=left[c*k+(d>>6)]>>(d&63)&1;
  if(!needed&&number>200)continue;
  F q[4],good{};compute(S[C[c]],S[D[d]],q);
  for(auto [r,delta]:A){
   auto const&f=q[r];
   for(int i=0;i<4;i++)good.b[i^(delta>>6)]|=twist(f.b[i],delta&63);
   if(good==full)break;
  }
  if(number<=200){
   auto exact=invert_for_B(good);
   auto Right=compileJ(2,3,X[C[c]],X[D[d]]);
   for(int b=0;b<256;b++){
    bool yes=false;each(X[a],[&](int z){int u=colJ[0][0][z]^colJ[1][1][b];yes|=(Right[u>>6]>>(u&63)&1)!=0;});
    if(yes!=exact.has(b))abort();
   }
   if(!needed&&good!=full)abort();
   ++pilot;
  }
  if(!needed)continue;
  ++raw;
  if(good==full){++full_;continue;}
  if(good.size()>240){++density;continue;}
  auto lit=invert_for_B(good);lit.add(tr(lit,tau));
  F bad{};for(int j=0;j<4;j++)bad.b[j]=~lit.b[j];
  auto hit=[&](F x,F y){for(int j=0;j<4;j++)if(x.b[j]&y.b[j])return true;return false;};
  bool possible=bad.size()>=16;
  for(int j=0;j<5&&possible;j++)possible&=hit(support[j][2],bad)&&hit(support[j][3],bad);
  if(!possible){++strict;continue;}
  bool exists=any_of(B.begin(),B.end(),[&](int b){return sub(X[b],bad);});
  if(exists){++live;if(live<=10)cout<<"inverse unresolved scope "<<C[c]<<" "<<D[d]<<" "<<bad.size()<<endl;}
  else ++strict;
  if(number%10000000==0)cerr<<"tested "<<number<<" unresolved "<<live<<endl;
 }
 cout<<"A16 anchored+inverse "<<a<<" ACD "<<number<<" solver-independent literal controls "<<pilot*256<<", postrank "<<raw
   <<", exact full "<<full_<<", |bad|<16 "<<density<<", support or B-domain exclusion "<<strict<<", remaining "<<live<<endl;
}
