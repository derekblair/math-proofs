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
#include <unordered_map>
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
bool hasline2(F f,int d,int s){
 int a=countr_zero(unsigned(s)),w[32],n=1;w[0]=0;
 for(int b=a+1;b<5;b++)if(s>>b&1){
  int bit=(a<4?(1<<a):0)^(b<4?(1<<b):0),del=((d&1)?bit:0)|((d&2)?bit<<4:0);
  for(int j=0;j<n;j++)w[n+j]=w[j]^del;n*=2;
 }
 bool ok=false;
 each(f,[&](int u){if(ok)return;for(int i=1;i<n;i++)if(!f.has(u^w[i]))return;ok=true;});
 return ok;
}
int placeM(int u,int k){int m=(1<<k)-1;return (u&m)|((u&~m)<<1);}
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();
 for(int j=0;j<64;j++)for(int i=0;i<3;i++)sig64[j]|=sig4[j>>(2*i)&3]<<(2*i);
 vector<F> Fs;ifstream in(argv[1]);F f;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;}
  if(support(f)==31&&!hats(f)&&!cabs(f))Fs.push_back(f);
 }
 sort(Fs.begin(),Fs.end(),[](F a,F b){return pair{a.size(),a}<pair{b.size(),b};});
 set<F>M;for(auto f:Fs){
  bool fresh=true;for(auto g:M)if(sub(g,f)){fresh=false;break;}
  if(fresh)for(int k=0;k<120;k++)M.insert(tr(f,pl[k]));
 }
 unordered_set<Relation,RH> bad;{ifstream in(argv[2]);Relation a;while(in>>hex>>a.a[0]){for(int k=1;k<32;k++)in>>a.a[k];bad.insert(a);}}
 if(bad.size()!=747105)return 3;
 vector<AtomRec>Flist;vector<int>lead,ag;
 for(int p=0;p<120;p++)if(pm[p][1]==1)ag.push_back(p);
 unordered_map<F,int,Hash>id;
 vector<array<uint32_t,2>> support;
 vector<array<uint32_t,2>> allowed;
 uint32_t covers[32]{};
 for(int a=0;a<32;a++)for(int b=0;b<32;b++){
  int x=placeM(a,0),y=placeM(b,1);
  if((x|y)==63&&(x&y))covers[a]|=1u<<b;
 }
 for(auto f:M){
  int i=Flist.size();id.emplace(f,i);Flist.push_back(atom(f));
  bool low=true;for(int p:ag)if(tr(f,pl[p])<f){low=false;break;}
  if(low)lead.push_back(i);
  array<uint32_t,2>a{},b{};
  for(int k=0;k<2;k++)for(int s=0;s<32;s++)if(popcount(unsigned(s))>=3 && hasline2(f,k+1,s)){a[k]|=1u<<s;b[k]|=covers[s];}
  support.push_back(a);allowed.push_back(b);
 }
 vector<array<int,24>> relative(Flist.size());
 for(int i=0;i<Flist.size();i++)for(int k=0;k<24;k++)relative[i][k]=id.at(tr(Flist[i].f,pl[ag[k]]));
 ofstream x(argv[3]),y(argv[4]);
 for(auto i:Flist){for(U w:i.f.b)x<<hex<<w<<" ";x<<dec<<"\n";}
 uint64_t count=0,hard=0,raw=0;
 for(int i:lead)for(int j=0;j<Flist.size();j++){
  ++raw;auto q=joint(Flist[i],Flist[j]);if(!bad.contains(q))continue;
  bool no=!((allowed[i][0]&support[j][0])||(allowed[i][1]&support[j][1]));
  ++count;hard+=no;y<<i<<" "<<j<<" "<<no<<"\n";
 }
 cout<<"source "<<Flist.size()<<" first "<<lead.size()<<" raw "<<raw<<" all bad "<<count<<" joint hard "<<hard<<endl;
}
