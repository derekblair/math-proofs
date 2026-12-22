#include "helpers.cpp"
struct AtomRec{F f;array<U,4> l,r;};
int sig4[4]{0,3,2,1},sig64[64];
U twist(U a,int d){
 if(d&1)a=((a&0x5555555555555555ull)<<1)|((a>>1)&0x5555555555555555ull);
 if(d&2)a=((a&0x3333333333333333ull)<<2)|((a>>2)&0x3333333333333333ull);
 if(d&4)a=((a&0x0f0f0f0f0f0f0f0full)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0full);
 if(d&8)a=((a&0x00ff00ff00ff00ffull)<<8)|((a>>8)&0x00ff00ff00ff00ffull);
 if(d&16)a=((a&0x0000ffff0000ffffull)<<16)|((a>>16)&0x0000ffff0000ffffull);
 if(d&32)a=(a<<32)|(a>>32);return a;
}
U SUM(U a,U b){
 if(!a||!b)return 0;
 if(popcount(a)+popcount(b)>64)return ~0ull;
 if(popcount(a)>popcount(b))swap(a,b);
 U r=0;for(;a;a&=a-1)r|=twist(b,countr_zero(a));return r;
}
AtomRec atom(F f){
 AtomRec a{};a.f=f;
 each(f,[&](int z){
  int p=z>>4,v=z&15,c=2*(p&1)+(v&1),s=0;
  for(int i=1;i<=3;i++)s|=((2*(p>>i&1)+(v>>i&1))<<(2*i-2));
  a.l[c]|=1ull<<s;a.r[sig4[c]]|=1ull<<sig64[s];
 });return a;
}
bool sub(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
struct Relation{array<U,32>a;auto operator<=>(Relation const&)const=default;};
Relation joint(AtomRec const&a,AtomRec const&b){
 Relation q{};
 for(int x=0;x<4;x++)for(int y=0;y<4;y++){
  q.a[x+4*y]=SUM(a.l[y],b.l[x]);
  q.a[16+x+4*y]=SUM(a.l[y],b.r[x]);
 }
 return q;
}
bool includes(Relation const&a,Relation const&b){
 for(int i=0;i<32;i++)if(b.a[i]&~a.a[i])return false;
 return true;
}
#include <random>
struct RH {
 size_t operator()(Relation const&r)const{
  size_t h=17;for(U w:r.a)h^=w+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);return h;
 }
};
struct Idx {
 vector<vector<int>> n;
 vector<int> cum;
 std::array<int,16> pos;
 unsigned key(Relation const&a)const{
  unsigned k=0;for(int i=0;i<16;i++)k|=((a.a[pos[i]>>6]>>(pos[i]&63))&1)<<i;return k;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();
 for(int j=0;j<64;j++)for(int i=0;i<3;i++)sig64[j]|=sig4[j>>(2*i)&3]<<(2*i);
 vector<F> Fs;ifstream in(argv[1]);F f;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;}
  if(support(f)==31&&!hats(f)&&!cabs(f))Fs.push_back(f);
 }
 sort(Fs.begin(),Fs.end(),[](F a,F b){return pair{a.size(),a}<pair{b.size(),b};});
 set<F> M;
 for(auto f:Fs){bool fresh=true;for(auto g:M)if(sub(g,f)){fresh=false;break;}if(fresh)for(int k=0;k<120;k++)M.insert(tr(f,pl[k]));}
 vector<AtomRec>L,R;
 vector<int> ag;for(int i=0;i<120;i++)if(pm[i][1]==1)ag.push_back(i);
 for(auto f:M){bool min=true;for(auto i:ag)if(tr(f,pl[i])<f){min=false;break;}if(min)L.push_back(atom(f));R.push_back(atom(f));}
 cerr<<"disjoint paired arm cap-free "<<L.size()<<" x "<<R.size()<<endl;
 vector<AtomRec> wild;
 for(auto p:R)if(p.f.size()==16)wild.push_back(p);
 set<Relation> SS;
 for(auto const&a:wild)for(auto const&b:wild)SS.insert(joint(a,b));
 vector<Relation> base(SS.begin(),SS.end());
 cerr<<"base leaves "<<wild.size()<<" relations "<<base.size()<<endl;
 std::array<Idx,24> ii;
 mt19937 g(918267);
 for(int h=0;h<ii.size();h++){
  auto &u=ii[h];
  std::array<int,2048> pos;
  for(int k=0;k<base[0].a.size()*64;k++)pos[k]=k;
  int l=h%3==0?0:h%3==1?1024:0,r=h%3==0?1024:2048;
  for(int i=l;i<l+16;i++)swap(pos[i],pos[i+g()%(r-i)]);
  copy(pos.begin()+l,pos.begin()+l+16,u.pos.begin());
  u.n.resize(65536);u.cum.resize(65536);
  for(int i=0;i<base.size();i++){int z=u.key(base[i]);u.n[z].push_back(i);++u.cum[z];}
  for(int j=0;j<16;j++)for(int k=0;k<65536;k++)if(k>>j&1)u.cum[k]+=u.cum[k^(1<<j)];
 }
 unordered_set<Relation,RH> misses;
 uint64_t hits=0,fail=0,seen=0,cert=0;
 for(auto const&a:L){
  int last=0;
  for(auto const&b:R){
   auto q=joint(a,b);++seen;
   if(seen%1000000==0)cerr<<"scanned "<<seen<<" pass "<<hits<<" misses "<<fail<<"/"<<misses.size()<<" inspected "<<cert<<endl;
   if(includes(q,base[last])){++hits;continue;}
   int best=-1,n=base.size()+1;unsigned key=0;
   for(int h=0;h<ii.size();h++){
    unsigned k=ii[h].key(q);
    if(ii[h].cum[k]<n){n=ii[h].cum[k];best=h;key=k;if(n==0)break;}
   }
   bool ok=false;
   if(n)for(unsigned k=key;;k=(k-1)&key){
    for(int z:ii[best].n[k]){++cert;if(includes(q,base[z])){ok=true;last=z;break;}}
    if(!k||ok)break;
   }
   if(ok){++hits;continue;}
   ++fail;misses.insert(q);
  }
 }
 cerr<<"exact cap-free subset witnesses, pairs "<<seen<<" proved "<<hits<<" other "<<fail<<" distinct "<<misses.size()<<endl;
 vector<Relation> out(misses.begin(),misses.end());
 sort(out.begin(),out.end());
 for(auto const&r:out){for(U w:r.a)cout<<hex<<w<<" ";cout<<"\n";}
}
