#define ONE_CROSS_LIB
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
struct Row{
 int a;vector<int>B,C,D,Cid,Did;
 vector<U> needs;
 vector<pair<int,int>> A;
 int words;
 uint64_t raw=0,fully=0,dense=0,strict=0,live=0,guard=0,all=0;
};
int main(int argc,char**argv){
 if(argc<4||argc%2 || (argc-2)/2 >= int(sizeof(size_t)*8))return 2;init();initJ();
 vector<F>X;vector<EndpointAtom>S;F f;ifstream in(argv[1]);
 for(int z=0;z<64;z++)for(int j=0;j<3;j++){
  int a=z>>(2*j)&3; sigma64[z]|=sig[a]<<(2*j);
  if(a==1)mask1[j]|=1ull<<z;if(a==3)mask3[j]|=1ull<<z;
 }
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){X.push_back(f);S.push_back(atom(f));}
 if(X.size()!=17595)return 3;
 vector<Row> K;set<int>Cset,Dset;
 for(int i=2;i<argc;i+=2){
  Row r;string row;ifstream d(argv[i]);d>>r.a;getline(d,row);
  for(auto p:{&r.B,&r.C,&r.D}){
   getline(d,row);int j;istringstream a(row);while(a>>j)p->push_back(j);
  }
  r.Cid.assign(X.size(),-1);r.Did.assign(X.size(),-1);
  for(int p=0;p<r.C.size();p++){r.Cid[r.C[p]]=p;Cset.insert(r.C[p]);}
  for(int p=0;p<r.D.size();p++){r.Did[r.D[p]]=p;Dset.insert(r.D[p]);}
  r.words=(r.D.size()+63)/64;r.needs.resize(r.C.size()*r.words);
  ifstream mask(argv[i+1],ios::binary);if(!mask.read(reinterpret_cast<char*>(r.needs.data()),r.needs.size()*sizeof(U)))return 5;
  if(mask.get()!=EOF)return 6;
  each(X[r.a],[&](int z){r.A.push_back({val(z,0),(val(z,3)<<2)|(val(z,1)<<4)|(val(z,2)<<6)});});
  if(r.A.size()<16)return 4;
  K.push_back(move(r));
 }
 F support[5][4];
 for(int z=0;z<256;z++)for(int k=0;k<5;k++){
  int x=k<4?val(z,k):2*(popcount(unsigned(z>>4))&1)+1-(popcount(unsigned(z&15))&1);
  support[k][x].set(z);
 }
 for(auto const&r:K)for(int b:r.B){
  if(X[b].size()<16||tr(X[b],tau)!=X[b])abort();
  for(int j=0;j<5;j++)for(int c:{2,3}){
   bool ok=false;for(int k=0;k<4;k++)ok|=bool(X[b].b[k]&support[j][c].b[k]);
   if(!ok)abort();
  }
 }
 cerr<<"union right domains "<<Cset.size()<<" "<<Dset.size()<<endl;
 uint64_t builds=0,time=0,controls=0,extra=0;
 for(int c:Cset)for(int d:Dset){
  if(++time%10000000==0)cerr<<"outer pairs "<<time<<" unique Q computed "<<builds<<endl;
  size_t choices=0;
  for(size_t r=0;r<K.size();r++){
   auto &p=K[r];int j=p.Cid[c],k=p.Did[d];
   if(j<0||k<0)continue;++p.all;
   if(p.needs[j*p.words+(k>>6)]>>(k&63)&1)choices|=size_t(1)<<r;
   else ++p.guard;
  }
  if(!choices)continue;
  ++builds;F q[4];compute(S[c],S[d],q);
  for(;choices;choices&=choices-1){
   Row &r=K[countr_zero(choices)];
   F good{};
   for(auto [t,delta]:r.A){
    auto const&f=q[t];for(int i=0;i<4;i++)good.b[i^(delta>>6)]|=twist(f.b[i],delta&63);
    if(good==full)break;
   }
   bool first = r.raw++ < 128;
   bool sampledDeep = good.size()<=240 && (r.strict<128 || r.raw%65521==0);
   if(first || sampledDeep){
    auto exact=invert_for_B(good);
    auto Right=compileJ(2,3,X[c],X[d]);
    for(int b=0;b<256;b++){
     bool yes=false;each(X[r.a],[&](int z){int u=colJ[0][0][z]^colJ[1][1][b];yes|=(Right[u>>6]>>(u&63)&1)!=0;});
     if(yes!=exact.has(b))abort();
    }
    if(first)controls+=256; else extra+=256;
   }
   if(good==full){++r.fully;continue;}
   if(good.size()>240){++r.dense;continue;}
   auto lit=invert_for_B(good);lit.add(tr(lit,tau));F bad;
   for(int j=0;j<4;j++)bad.b[j]=~lit.b[j];
   auto hit=[&](F x,F y){for(int j=0;j<4;j++)if(x.b[j]&y.b[j])return true;return false;};
   bool possible=bad.size()>=16;
   for(int j=0;j<5&&possible;j++)possible&=hit(support[j][2],bad)&&hit(support[j][3],bad);
   if(!possible){++r.strict;continue;}
   bool exists=any_of(r.B.begin(),r.B.end(),[&](int b){return sub(X[b],bad);});
   if(exists){if(r.live++<10)cout<<"inverse unresolved "<<r.a<<" "<<c<<" "<<d<<" bad "<<bad.size()<<endl;}
   else ++r.strict;
  }
 }
 uint64_t live=0;
 for(auto const&r:K){
  live+=r.live;
  cout<<"group inverse A "<<r.a<<" ACD "<<r.all<<" anchored "<<r.guard<<" post "<<r.raw
      <<" full "<<r.fully<<" dense "<<r.dense<<" strict "<<r.strict<<" unresolved "<<r.live<<endl;
 }
 cout<<"shared C,D right outputs "<<builds<<" emitted outer pairs "<<time<<" literal controls "<<controls<<endl;
 cerr<<"extra stratified deep inverse controls: "<<extra<<endl;
 return live!=0;
}
