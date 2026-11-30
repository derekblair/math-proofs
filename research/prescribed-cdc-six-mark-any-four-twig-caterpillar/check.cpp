#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using F=array<U,16>; using C=array<uint8_t,64>;
struct Node{F colors; C cuts; auto operator<=>(Node const&)const=default;};
static_assert(sizeof(Node)==192);
struct H{size_t operator()(Node const&x) const{U h=23;for(U y:x.colors)h=h*137438953471ULL^y;for(U g:x.cuts)h=h*137438953471ULL^g;return h;}};
int bit(int i){return 1<<i;}
bool at(F const&f,int b){return (f[b/64]>>b%64)&1;}
void put(F&f,int b){f[b/64]|=1ull<<(b%64);}
template<class G>void take(F const&f,G g){
 for(int b=0;b<16;b++)for(U w=f[b];w;w&=w-1)g(64*b+countr_zero(w));
}
int count(F const&f){int s=0;for(U x:f)s+=popcount(x);return s;}
using Word=array<uint8_t,6>;
array<Word,1024> decoder;
array<array<array<int,1024>,6>,2> update;
int code(Word a){
 int h=0,l=0;
 for(int i=0;i<5;i++){h|=(a[i]/2)<<i;l|=(a[i]%2)<<i;}
 return h*32+l;
}
void init(){
 for(int n=0;n<1024;n++){
  auto &a=decoder[n];a[5]=1;
  for(int k=0;k<5;k++){a[k]=2*(n>>(5+k)&1)+(n>>k&1);a[5]^=a[k];}
  for(int i=0;i<6;i++)for(int fork=0;fork<2;fork++){
   Word t;
   int palette[2][4]={{0,2,1,3},{0,3,1,2}};
   for(int j=0;j<6;j++)t[j]=palette[fork][a[j]];
   t[i]^=fork==0?3:2;
   update[fork][i][n]=code(t);
  }
 }
}
bool keep_mask(int m){return popcount(unsigned(m))==1||popcount(unsigned(m))==5;}
Node proj(Node z){
 for(int m=0;m<64;m++)if(!keep_mask(m))z.cuts[m]=0;
 return z;
}
Node append_leaf(Node const&x,int p){
 Node z{};
 for(int k=0;k<64;k++){
  int b=k>>p&1,c=x.cuts[k]+b,d=x.cuts[63^k]+(1-b);
  // Choose side of the new internal fork, then pay its incoming stem.
  z.cuts[k]=min({c,1+d,4});
 }
 take(x.colors,[&](int ix){
   put(z.colors,update[0][p][ix]);put(z.colors,update[1][p][ix]);
 });
 return z;
}
bool periodic(F const&x,int n){
 if(n%4)return false;
 for(int i=0;i<6;i++)for(int j=0;j<i;j++){
  int f=(bit(i)|bit(j))&31;
  bool ok=true;take(x,[&](int u){ok&=at(x,u^f)&&at(x,u^(32*f));});
  if(ok)return true;
 }
 return false;
}
Node permute(Node const&x,Word const&map){
 Node y{};
 take(x.colors,[&](int n){
  Word t{};for(int i=0;i<6;i++)t[map[i]]=decoder[n][i];put(y.colors,code(t));
 });
 for(int m=0;m<64;m++){
  int k=0;for(int i=0;i<6;i++)if(m>>i&1)k|=1<<map[i];
  y.cuts[k]=x.cuts[m];
 }
 return y;
}
Node norm(Node const&x){
 array<array<int,5>,6> sig;
 for(int i=0;i<6;i++)sig[i]={0,0,0,x.cuts[bit(i)],x.cuts[63^bit(i)]};
 take(x.colors,[&](int n){for(int i=0;i<6;i++)if(decoder[n][i]<3)++sig[i][decoder[n][i]];});
 Word source{0,1,2,3,4,5};stable_sort(source.begin(),source.end(),[&](int a,int b){return sig[a]<sig[b];});
 array<int,6> begin{},end{};
 for(int i=0,j;i<6;i=j){
  for(j=i+1;j<6&&sig[source[i]]==sig[source[j]];j++);
  for(int k=i;k<j;k++){begin[k]=i;end[k]=j;}
 }
 constexpr int bits=63;
 Word map{};Node best{};bool first=true;
 auto visit=[&](auto&&g,int pos,int used)->void {
  if(pos==6){
   Node y=permute(x,map);
   if(first||y<best){first=false;best=y;}
   return;
  }
  for(int i=begin[pos];i<end[pos];i++)if(!(used>>i&1)){
   map[source[pos]]=i;g(g,pos+1,used|bit(i));
  }
 };
 visit(visit,0,0);
 return best;
}
int main(int argc,char**argv){
 assert(argc==5);init();
 auto from=[](char const*path){
  unordered_set<Node,H> T;
  ifstream in(path,ios::binary);Node x;
  while(in.read((char*)&x,sizeof x)){assert(proj(x)==x);assert(T.insert(x).second);}
  assert(in.gcount()==0);return T;
 };
 auto old=from(argv[1]),delta=from(argv[2]);
 assert(old.size()==301169&&!delta.empty());
 for(auto const& x:delta)assert(!old.contains(x));
 ifstream tab(argv[4]);string word,cap;
 unordered_set<Node,H> bases[5],included[5];
 int raw=0;
 while(tab>>word>>cap){
  ++raw;
  uint64_t f=stoull(word,nullptr,16);
  Node z{};
  for(int u=0;u<64;u++)if(f>>u&1){
   Word x{uint8_t(u&3),uint8_t(u>>2&3),uint8_t(u>>4&3),uint8_t(1^(u&3)^(u>>2&3)^(u>>4&3)),0,0};
   put(z.colors,code(x));
  }
  if(periodic(z.colors,count(z.colors)))continue;
  int ar=0;for(int i=0;i<4;i++)if(cap[1<<i]!='0')++ar;
  for(int m=0;m<64;m++)if(keep_mask(m)){
   int j=0;for(int b=0;b<4;b++)if(m>>b&1)j|=1<<b;
   z.cuts[m]=cap[j]-'0';
  }
  auto x=norm(z);
  assert(old.contains(x)||delta.contains(x));
  (old.contains(x)?included[ar]:bases[ar]).insert(x);
 }
 assert(raw==2871);
 for(int s=1;s<=4;s++)cout<<"Literal roots "<<s<<" prior "<<included[s].size()<<" delta "<<bases[s].size()<<endl;
 assert(included[4].size()==509&&bases[4].size()==514&&bases[1].size()==1&&bases[2].size()==2&&bases[3].size()==27);
 unordered_set<Node,H> graft;
 for(int pass=0;pass<2;pass++){
  uint64_t keepOld=0,keepNew=0,pure=0,wide=0;
  for(auto const& a:pass?delta:old)for(int m=0;m<6;m++){
   auto v=proj(append_leaf(a,m));int n=count(v.colors);
   if(n>512){
    ++wide;
    if(pass&&n<=1022&&!periodic(v.colors,n))graft.insert(norm(v));
   }else if(periodic(v.colors,n))++pure;
   else{
    auto w=norm(v);
    if(old.contains(w))++keepOld;
    else {assert(pass&&delta.contains(w));++keepNew;}
   }
  }
  cout<<(pass?"Delta":"Prior")<<" transitions to prior "<<keepOld<<" delta "<<keepNew<<" oversized "<<wide<<" periodic "<<pure<<endl;
 }
 vector<Node> files(graft.begin(),graft.end());sort(files.begin(),files.end());
 ofstream g(argv[3],ios::binary);for(auto const& x:files)g.write((char*)&x,sizeof x);
 cout<<"Independent new overwide grafts "<<files.size()<<endl;
 return 0;
}
