#define STRICT_LIB
#include "strict.cpp"
#include <sstream>
struct TV { U pin,zero,other; array<uint8_t,16>c;auto operator<=>(TV const&)const=default; };
U sig(int low,int high){return 1ull<<(low+32*high);}
int placeTwig(int w){return (w&1)|((w&14)<<1);}
U mult(U a,U b){return U(xorprod(uint32_t(a),uint32_t(b))|xorprod(uint32_t(a>>32),uint32_t(b>>32))) |
 (U(xorprod(uint32_t(a),uint32_t(b>>32))|xorprod(uint32_t(a>>32),uint32_t(b)))<<32);}
U swapSig(U w){return U(swaplow(uint32_t(w)))|(U(swaplow(uint32_t(w>>32)))<<32);}
struct Pair{End a,b;};
struct EndSig {U line,oppo;auto operator<=>(EndSig const&)const=default;};
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();initJ();
 if(!ifstream(argv[1])||!ifstream(argv[2]))return 3;
 set<End> req;vector<Pair> edges;
 ifstream ghosts(argv[2]);string line;
 auto cap=[&](string s,int at){replace(s.begin(),s.end(),',',' ');int u,v,w;istringstream(s)>>u>>v>>w;return at==0?u:at==1?v:w;};
 while(getline(ghosts,line)){
  string l,r,h,x,y,c,d;
  if(!(istringstream(line)>>l>>r>>h>>x>>y>>c>>d)||h!="shorts")continue;
  End a{uint32_t(stoul(l,nullptr,16)),uint8_t(x[0]-'0'),uint8_t(x[1]-'0'),uint8_t(cap(c,0)),uint8_t(cap(c,1)),uint8_t(cap(c,2))};
  End b{uint32_t(stoul(r,nullptr,16)),uint8_t(x[2]-'0'),uint8_t(x[3]-'0'),uint8_t(cap(d,0)),uint8_t(cap(d,1)),uint8_t(cap(d,2))};
  req.insert(a);req.insert(b);edges.push_back({a,b});
 }
 cerr<<"screen edges "<<edges.size()<<", endpoints "<<req.size()<<endl;
 if(edges.size()!=124596||req.size()!=6228)return 4;
 map<Head,set<TV>> T,V;
 ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f))continue;
  set<pair<F,array<uint8_t,16>>> done;
  auto al=cabs(f);
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);auto cg=cp(c,k);int ct=get(cg,1);
   if(!done.insert({g,cg.a}).second)continue;
   TV t{},v{};t.c=v.c=cg.a;
   uint32_t tlo=0,vlo=0;int ts=0,vs=0;
   auto gl=al?cabs(g):0;
   each(g,[&](int z){
    int p=z>>4,w=z&15;
    int t0=placeTwig(p^w),t1=placeTwig(p),v0=p<<1,v1=(p^w)<<1;
    tlo|=1u<<t0;ts|=1<<(p&1);
    t.pin|=sig(t0,w&1);t.zero|=sig(t0,0);t.other|=sig(t1,0);
    v.zero|=sig(v0,w&1);v.other|=sig(v1,w&1);
    if(gl>>p&1){vlo|=1u<<v0;vs|=1<<(p&1);v.pin|=sig(v0,0);}
   });
   T[{tlo,uint8_t(ts),uint8_t(ct)}].insert(t);
   if(gl)V[{vlo,uint8_t(vs),uint8_t(ct)}].insert(v);
  }
 }
 cerr<<"Arm heads "<<T.size()<<","<<V.size()<<endl;
 map<End,set<EndSig>> A;
 for(auto const&[t,TS]:T)for(auto const&[v,VS]:V){
  End key{xorprod(t.low,v.low),t.scalar,v.scalar,uint8_t(product[t.cut][2]),uint8_t(product[v.cut][2]),uint8_t(product[t.cut][v.cut])};
  if(!req.contains(key))continue;
  auto &out=A[key];
  for(auto const&t:TS)for(auto const&v:VS){
   EndSig e{mult(t.pin,v.pin),swapSig(mult(t.zero,v.zero)|mult(t.other,v.other))};
   out.insert(e);
  }
 }
 size_t n=0,mi=1000000,ma=0;for(auto const&[e,x]:A){n+=x.size();mi=min(mi,x.size());ma=max(ma,x.size());}
 cerr<<"exact endpoint signatures "<<n<<" min "<<mi<<" max "<<ma<<" in "<<A.size()<<endl;
 uint64_t hit=0,bad=0;
 for(auto const&[a,b]:edges)for(auto const&x:A.at(a))for(auto const&y:A.at(b)){
  if((x.line&y.oppo)||(y.line&x.oppo))++hit;
  else ++bad;
 }
 cout<<"cap-free code-pairs "<<hit+bad<<" hits "<<hit<<" missed "<<bad<<endl;
 return bad!=0;
}
