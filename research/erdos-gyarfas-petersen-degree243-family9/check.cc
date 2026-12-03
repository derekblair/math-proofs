#include "doubled_square.hpp"
struct Entry{int a,b,j;};
static constexpr int HALF=6561, FULL=43046721;
uint16_t mod3_four[65536];
int expand4(uint16_t t){
 int g=0,p=1;
 for(int i=0;i<4;i++){
  g+=(t%16%3)*p;t/=16;p*=3;
 }
 return g;
}
struct Map{
 uint64_t lo[HALF],hi[HALF];
 int pullback(int v)const{
  uint64_t x=lo[v%HALF]+hi[v/HALF];
  int r=0,p=1;
  for(int j=0;j<4;j++,p*=81){r+=mod3_four[x&65535]*p;x>>=16;}
  return r;
 }
};
int direct_pullback(const int M[16][16],int v){
 int a[16],p=1,code=0;
 for(int j=0;j<16;j++,v/=3)a[j]=v%3;
 for(int j=0;j<16;j++,p*=3){
  int s=0;
  for(int i=0;i<16;i++)s+=M[j][i]*a[i];
  code+=(s%3)*p;
 }
 return code;
}
void build(Map& L,const int M[16][16]){
 for(int i=0;i<HALF;i++){
  uint64_t x=0,y=0;
  for(int a=15;a>=0;a--){
   int h=i,s=0,t=0;
   for(int b=0;b<8;b++,h/=3){s+=(h%3)*M[a][b];t+=(h%3)*M[a][b+8];}
   x=(x<<4)|(s%3);y=(y<<4)|(t%3);
  }
  L.lo[i]=x;L.hi[i]=y;
 }
}
int negateVoltage(int w){
 int f=0,p=1;
 for(int j=0;j<16;j++,p*=3){f+=(3-w%3)%3*p;w/=3;}
 return f;
}
bool literal(const vector<int>& w,bool circ){
 if(w.size()<2 ||set<int>(w.begin(),w.end()).size()!=w.size())return false;
 for(int j=0;j+(circ?0:1)<(int)w.size();j++){
  auto &row=G[w[j]];if(find(row.begin(),row.end(),w[(j+1)%w.size()])==row.end())return false;
 }
 return true;
}
int search(){
 for(half=4;half<=8;half*=2){
  C0.clear();
  for(root=0;root<n;root++){w={root};enum_cycles(root,U(1)<<root);}
  for(size_t i=0;i<C0.size();i++)for(size_t j=i+1;j<C0.size();j++){
   auto &c=C0[i],&d=C0[j];if(c.bits&d.bits)continue;
   U used=c.bits|d.bits;
   for(int a=0;a<half;a++)for(int b=0;b<2*half;b++){
    P={c.w[a]};
    if(path1(c.w[a],d.w[b],used,c.w[a+half],d.w[(b+half)%(2*half)])){
     assert(literal(c.w,true)&&literal(d.w,true)&&literal(P,false)&&literal(Q,false));
     assert((int)c.w.size()==2*half&&(int)d.w.size()==2*half);
     assert(P.front()==c.w[a]&&Q.front()==c.w[a+half]&&P.back()==d.w[b]&&Q.back()==d.w[(b+half)%(2*half)]);
     assert(P.size()+Q.size()==2*half+2);
     assert(P.size()==size_t(half+1)&&Q.size()==size_t(half+1));
     U x=used;
     for(auto r:{P,Q})for(int j=1;j+1<(int)r.size();j++){
      assert(!(x>>r[j]&1));x|=U(1)<<r[j];
     }
     return half;
    }
   }
  }
 }
 return 0;
}
int main(int argc,char**argv){
 if(argc!=1)return 2;
 int m,k;cin>>m>>k;assert(m==45);
 vector<Entry>L;
 vector<int> parent(30);iota(parent.begin(),parent.end(),0);
 function<int(int)> f=[&](int u){return parent[u]==u?u:f(parent[u]);};
 int q=0;
 for(int i=0,a,b;i<m;i++){
  cin>>a>>b;int x=f(a),y=f(b);
  int j=-1;if(x!=y)parent[x]=y;else j=q++;
  L.push_back({a,b,j});
 }
 assert(q==16);
 for(int j=0;j<65536;j++)mod3_four[j]=expand4(j);
 vector<Map> maps(k);
 for(int z=0;z<k;z++){
  int M[16][16];
  for(auto&r:M)for(int&a:r)cin>>a;
  build(maps[z],M);
  // Each lookup is a linear partial evaluation; check both independently.
  for(int i=0;i<HALF;i++){
   assert(maps[z].pullback(i)==direct_pullback(M,i));
   assert(maps[z].pullback(i*HALF)==direct_pullback(M,i*HALF));
  }
  uint64_t rng=211ULL+z;
  for(int j=0;j<2500;j++){
   rng=rng*6364136223846793005ULL+1;
   int v=(rng>>20)%FULL;
   assert(maps[z].pullback(v)==direct_pullback(M,v));
  }
 }
 const int from=1,to=FULL;
 vector<bool> was(FULL);
 int classes=0,miss=0,a4=0,a8=0;
 uint64_t h=0xcbf29ce484222325ull;
 n=90;
 for(int v=from;v<to;v++){
  if(was[v])continue;
  vector<int> orbit{v,negateVoltage(v)};
  for(auto&m:maps){int z=m.pullback(v);orbit.push_back(z);orbit.push_back(negateVoltage(z));}
  for(int z:orbit)was[z]=true;
  int d[16],w=v;
  for(int i=0;i<16;i++,w/=3)d[i]=w%3;
  for(auto &row:G)row.clear();
  for(auto [a,b,j]:L){
   int x=j<0?0:d[j];
   for(int i=0;i<3;i++){
    int u=3*a+i,t=3*b+(i+x)%3;
    G[u].push_back(t);G[t].push_back(u);
   }
  }
  int s=search();++classes;
  h=(h^uint64_t(16*v+s))*0x100000001b3ull;
  if(!s){++miss;cout<<"holdout "<<v<<endl;}
  else if(s==4)++a4;
  else if(s==8)++a8;
  if(classes%50000==0)cerr<<v<<" representatives "<<classes<<" holdouts "<<miss<<endl;
 }
 for(int z=from;z<to;z++)assert(was[z]);
 cout<<"range "<<from<<" "<<to<<" reps "<<classes<<" scale4 "<<a4<<" scale8 "<<a8<<" holdouts "<<miss<<" digest "<<h<<endl;
}
