#define ONE_CROSS_LIB
#include "strict.cpp"
#include <sstream>
struct TV { U pin,zero,other; array<uint8_t,16>c;auto operator<=>(TV const&)const=default; };
U sig(int z,int special){return 1ull<<(low(z)+32*bitHi(z,special));}
U mult(U a,U b){return U(xorprod(uint32_t(a),uint32_t(b))|xorprod(uint32_t(a>>32),uint32_t(b>>32))) |
 (U(xorprod(uint32_t(a),uint32_t(b>>32))|xorprod(uint32_t(a>>32),uint32_t(b)))<<32);}
U swapSig(U w){return U(swaplow(uint32_t(w)))|(U(swaplow(uint32_t(w>>32)))<<32);}
struct Pair{End a,b;};
struct EndSig {U line,oppo;array<uint8_t,32> caps;auto operator<=>(EndSig const&)const=default;};
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();initJ();
 set<End> req[2];vector<Pair> edges;
 ifstream ghosts(argv[2]);string line;
 auto three=[](string s){replace(s.begin(),s.end(),',',' ');array<unsigned,3>a;istringstream(s)>>a[0]>>a[1]>>a[2];return a;};
 while(getline(ghosts,line)){
  string l,r,h,x,y,c,d;
  if(!(istringstream(line)>>l>>r>>h>>x>>y>>c>>d)||h!="codes")continue;
  replace(x.begin(),x.end(),',',' ');unsigned p,q,s,t;istringstream(x)>>p>>q>>s>>t;
  auto i=three(c),j=three(d);
  End a{uint32_t(stoul(l,nullptr,16)),uint8_t(p),uint8_t(q),uint8_t(i[0]),uint8_t(i[1]),uint8_t(i[2])};
  End b{uint32_t(stoul(r,nullptr,16)),uint8_t(s),uint8_t(t),uint8_t(j[0]),uint8_t(j[1]),uint8_t(j[2])};
  req[0].insert(a);req[1].insert(b);edges.push_back({a,b});
 }
 cerr<<"screen edges "<<edges.size()<<", endpoints "<<req[0].size()<<","<<req[1].size()<<endl;
 map<H,set<TV>> T[2],V;
 ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f))continue;
  set<pair<F,array<uint8_t,16>>> done;
  auto al=cabs(f);
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);auto cg=cp(c,k);
   if(!done.insert({g,cg.a}).second)continue;
   H t[2]{},v{};
   for(int m=1;m<=3;m++){
    v.c[m-1]=get(cg,map0(0,m));for(int j=0;j<2;j++)t[j].c[m-1]=get(cg,map0(1+j,m));
   }
   TV tv[2]{},vv{};for(int j=0;j<2;j++)tv[j].c=cg.a;vv.c=cg.a;
   auto gl=al?cabs(g):0;
   each(g,[&](int z){
    int p=z>>4,w=z&15,y=colJ[0][0][z];
    for(int j=0;j<2;j++){
     int x=colJ[1+j][1][z];
     t[j].lo|=1u<<low(x);
     t[j].bits|=(1<<(j==0?p&1:(p&1)|((p^w)&2)));
     tv[j].pin|=sig(x,0);tv[j].zero|=sig(x,1);tv[j].other|=sig(tauJ[x],1);
    }
    vv.zero|=sig(y,1);vv.other|=sig(tauJ[y],1);
    if(gl>>p&1){v.lo|=1u<<low(y);v.bits|=1<<(p&1);vv.pin|=sig(y,0);}
   });
   for(int j=0;j<2;j++)T[j][t[j]].insert(tv[j]);
   if(gl)V[v].insert(vv);
  }
 }
 cerr<<"Arm heads "<<T[0].size()<<","<<T[1].size()<<","<<V.size()<<endl;
 map<End,set<EndSig>> A[2];
 for(int j=0;j<2;j++){
  int re[32];for(int m=0;m<32;m++)re[m]=map0(1+j,m);
  for(auto const&[t,TS]:T[j])for(auto const&[v,VS]:V){
   End key{xorprod(t.lo,v.lo),t.bits,v.bits,uint8_t(product[t.c[0]][v.c[0]]),uint8_t(product[t.c[1]][v.c[1]]),uint8_t(product[t.c[2]][v.c[2]])};
   if(!req[j].contains(key))continue;
   auto &out=A[j][key];
   for(auto const&t:TS)for(auto const&v:VS){
    EndSig e{mult(t.pin,v.pin),swapSig(mult(t.zero,v.zero)|mult(t.other,v.other)),{}};
    for(int m=0;m<32;m++)e.caps[m]=product[get(C{v.c},m>>1)][get(C{t.c},re[m])];
    out.insert(e);
   }
  }
  size_t n=0,mi=1000000,ma=0;for(auto const&[e,x]:A[j]){n+=x.size();mi=min(mi,x.size());ma=max(ma,x.size());}
  cerr<<"exact endpoint signatures "<<j<<" "<<n<<" min "<<mi<<" max "<<ma<<" in "<<A[j].size()<<endl;
 }
 int Ct[18][18]{};
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){Ct[i][j]|=a+c>=4&&b+d>=4;});});
 uint64_t hit=0,bad=0,pairs=0,free=0;
 for(auto const&[a,b]:edges)for(auto const&x:A[0].at(a))for(auto const&y:A[1].at(b)){
  ++pairs;
  if((x.line&y.oppo)||(y.line&x.oppo)){++hit;continue;}
  bool ok=true;for(int m=1;m<32;m++){int d=(m^(m>>1))&1;if(!Ct[x.caps[m]][y.caps[m^(3*d)]]){ok=false;break;}}
  if(!ok){++free;continue;}
  if(bad++<10)cout<<"strict and one-line fail upper cuts "<<hex<<a.low<<" "<<b.low<<dec<<" codes "<<unsigned(a.a)<<" "<<unsigned(a.b)<<" "<<unsigned(b.a)<<" "<<unsigned(b.b)<<endl;
 }
 cout<<"pairs "<<pairs<<" projected hits "<<hit<<" full upper-cut fails "<<free<<" residual "<<bad<<endl;
}
