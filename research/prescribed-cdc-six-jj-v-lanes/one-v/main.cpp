#include "../one-cross/helpers.cpp"
struct H2{U a,b;int c;auto operator<=>(H2 const&)const=default;};
int cDom[18][18]{};
bool weaker(H2 a,H2 b){return !(a.a&~b.a)&&!(a.b&~b.b)&&cDom[a.c][b.c];}
vector<H2> lower(set<H2> const &X){
 vector<H2> r(X.begin(),X.end()),o;
 sort(r.begin(),r.end(),[](H2 a,H2 b){
  int x=popcount(a.a)+popcount(a.b),y=popcount(b.a)+popcount(b.b);
  if(x!=y)return x<y;
  int ar=0,br=0;for(int k=1;k<18;k++){ar+=cDom[a.c][k];br+=cDom[b.c][k];}if(ar!=br)return ar>br;
  return a<b;});
 for(auto x:r){bool ok=true;for(auto y:o)if(weaker(y,x)){ok=false;break;}if(ok)o.push_back(x);}
 return o;
}
U sig2(int z){return 1ull<<(low(z)+32*bitHi(z,0));}
U moveXor(U w,int d){
  if(d&1)w=((w&0x5555555555555555ull)<<1)|((w>>1)&0x5555555555555555ull);
  if(d&2)w=((w&0x3333333333333333ull)<<2)|((w>>2)&0x3333333333333333ull);
  if(d&4)w=((w&0x0f0f0f0f0f0f0f0full)<<4)|((w>>4)&0x0f0f0f0f0f0f0f0full);
  if(d&8)w=((w&0x00ff00ff00ff00ffull)<<8)|((w>>8)&0x00ff00ff00ff00ffull);
  if(d&16)w=((w&0x0000ffff0000ffffull)<<16)|((w>>16)&0x0000ffff0000ffffull);
  if(d&32)w=(w<<32)|(w>>32);
  return w;
}
U mul(U a,U b){
 if(popcount(a)+popcount(b)>64)return ~0ull;
 if(popcount(a)>popcount(b))swap(a,b);
 U z=0;for(;a;a&=a-1)z|=moveXor(b,countr_zero(a));return z;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();initJ();
 for(int a=1;a<18;a++)for(int b=1;b<18;b++){
  bool ok=true;eachPair(masks[b],[&](int x,int y){
   bool yes=false;eachPair(masks[a],[&](int u,int v){yes|=u>=x&&v>=y;});ok&=yes;
  });cDom[a][b]=ok;
 }
 set<H2>T[4][2],V;ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f))continue;
  auto al=cabs(f);
  set<pair<F,int>> done;
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);auto cg=cp(c,k);int s=get(cg,1);
   if(!done.insert({g,s}).second)continue;
   if(al){
    H2 v{0,0,2};int gl=cabs(g);
    each(g,[&](int z){if(gl>>(z>>4)&1)v.a|=sig2(colJ[0][0][z]);});
    V.insert(v);continue;
   }
   for(int i=0;i<4;i++)for(int j=0;j<2;j++){
    H2 a{0,0,i?s:2};
    each(g,[&](int z){int t=colJ[i][j][z];a.a|=sig2(t);a.b|=sig2(tauJ[t]);});
    T[i][j].insert(a);
   }
  }
 }
 auto vs=lower(V);vector<H2> Tm[4][2];
 for(int i=0;i<4;i++)for(int j=0;j<2;j++)Tm[i][j]=lower(T[i][j]);
 int compat[18][18]{};
 for(int i=1;i<18;i++)for(int j=1;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){compat[i][j]|=a+c>=4&&b+d>=4;});});
 set<H2> L;
 for(auto v:vs)for(auto t:Tm[1][1])L.insert({mul(v.a,t.a),0,product[v.c][t.c]});
 auto Vs=lower(L);cerr<<"anchored endpoint lower "<<Vs.size()<<"/"<<L.size()<<endl;
 for(auto [i,j]:{pair{0,1},pair{0,2},pair{1,2},pair{2,3}}){
  set<H2> R;
  for(auto a:Tm[i][0])for(auto b:Tm[j][1])R.insert({mul(a.a,b.a)|mul(a.b,b.b),0,product[a.c][b.c]});
  auto Rs=lower(R);cerr<<"opposite "<<i<<" "<<j<<" lower "<<Rs.size()<<"/"<<R.size()<<endl;
  uint64_t a=0,b=0;
  for(auto l:Vs)for(auto r:Rs)if(compat[l.c][r.c]){
   ++a;if(!(l.a&r.a)){++b;if(b<=5)cout<<hex<<l.a<<" "<<r.a<<dec<<" caps "<<l.c<<" "<<r.c<<endl;}
  }
  cout<<"DONE "<<i<<" "<<j<<" upper cuts "<<a<<" misses "<<b<<endl;
 }
}
