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
int pack(array<int,6> const&q){return q[2]|q[3]<<2|q[4]<<4|q[0]<<6|q[1]<<8;}
Relation rotateRel(Relation const&x,array<int,6> const&p,bool sigma){
 Relation y{};
 for(int m=0;m<32;m++)for(U u=x.a[m];u;u&=u-1){
  int z=64*(m&15)+countr_zero(u);array<int,6>a{z>>6&3,z>>8&3,z&3,z>>2&3,z>>4&3,0},b{};
  a[5]=((m>>4)*2)^a[0]^a[1]^a[2]^a[3]^a[4];
  for(int i=0;i<6;i++)b[p[i]]=sigma?sig4[a[i]]:a[i];
  int w=pack(b)+1024*(m>>4);y.a[w>>6]|=1ull<<(w&63);
 }
 return y;
}
bool hits(Relation const&a,Relation const&b){
 for(int k=0;k<32;k++)if(a.a[k]&b.a[k])return true;
 return false;
}
struct Block{int i;U w;};
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();
 for(int i=0;i<64;i++)for(int j=0;j<3;j++)sig64[i]|=sig4[i>>(2*j)&3]<<(2*j);
 vector<AtomRec> atoms;set<F> m;F f;ifstream cat(argv[1]);
 while(cat>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;cat>>q;}
  if(support(f)==31&&!hats(f)&&!cabs(f)&&f.size()==16)for(int j=0;j<120;j++)m.insert(tr(f,pl[j]));
 }
 for(auto f:m)atoms.push_back(atom(f));
 vector<Relation> leaf;for(auto const&a:atoms)for(auto const&b:atoms)leaf.push_back(joint(a,b));
 vector<array<int,6>>P;array<int,6> p{0,1,2,3,4,5};
 do if(p[0]>=2&&p[1]>=2&&is_sorted(p.begin()+2,p.end()))P.push_back(p);while(next_permutation(p.begin(),p.end()));
 set<Relation> R;
 for(auto p:P)for(auto const&w:leaf)R.insert(rotateRel(w,p,true));
 vector<Relation>B(R.begin(),R.end());int words=(B.size()+63)/64;
 cerr<<"leaf "<<leaf.size()<<" placements "<<P.size()<<" distinct normals "<<B.size()<<endl;
 vector<vector<U>> bits(2048,vector<U>(words));
 array<int,2048> freq{},ord{};
 for(int h=0;h<B.size();h++)for(int j=0;j<32;j++)for(U u=B[h].a[j];u;u&=u-1){
  int k=64*j+countr_zero(u);bits[k][h>>6]|=1ull<<(h&63);++freq[k];
 }
 for(int k=0;k<2048;k++)ord[k]=k;
 sort(ord.begin(),ord.end(),[&](int i,int j){return pair{freq[i],i}>pair{freq[j],j};});
 vector<Block> all;for(int k=0;k<words;k++)all.push_back({k,~0ull});
 if(B.size()%64)all.back().w=(1ull<<(B.size()%64))-1;
 uint64_t checks=0,tested=0,rows=0,fail=0,dec=0;
 Relation q;ifstream in(argv[2]);vector<Block> c;
 while(in>>hex>>q.a[0]){
  for(int j=1;j<32;j++)in>>q.a[j];++rows;
  c=all;
  for(int k:ord){
   if(!(q.a[k>>6]>>(k&63)&1))continue;
   ++checks;
   int n=0;
   for(auto r:c){++tested;r.w&=~bits[k][r.i];if(r.w)c[n++]=r;}
   c.resize(n);if(!n)break;
  }
  if(c.size()){
   ++fail;
   if(fail<=4){
    int node=c[0].i*64+countr_zero(c[0].w);
    cout<<"bad scope witness "<<rows<<" "<<node<<endl;
    for(U w:q.a)cout<<hex<<w<<" ";cout<<dec<<endl;
    for(U w:B[node].a)cout<<hex<<w<<" ";cout<<dec<<endl;
   }
  }
  if(rows%50000==0)cerr<<"queries "<<rows<<" colour rows "<<checks<<" candidate words "<<tested<<" misses "<<fail<<endl;
 }
 cout<<"mixed placed leaves test rows "<<rows<<", normals "<<B.size()<<", colour selections "<<checks<<", candidate words "<<tested<<", misses "<<fail<<endl;
 return fail!=0;
}
