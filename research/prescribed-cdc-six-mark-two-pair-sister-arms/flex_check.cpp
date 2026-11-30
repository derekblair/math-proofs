#include <memory>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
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
 assert(argc==2||argc==3);
 init();
 unordered_set<Node,H> set, graft;
 ifstream in(argv[1],ios::binary);
 Node z;while(in.read(reinterpret_cast<char*>(&z),sizeof z)){
  assert(set.insert(z).second);
  assert(count(z.colors)<=512);
 }
 assert(in.gcount()==0);
 struct Twig {int mark;shared_ptr<Twig> left,right;};
 using T=shared_ptr<Twig>;
 auto leaf=[](int a){return make_shared<Twig>(Twig{a,{},{}});};
 auto fork=[](T a,T b){return make_shared<Twig>(Twig{-1,a,b});};
 auto branches=[&](int a,int b){
  auto c=fork(leaf(a),leaf(b));
  return array<T,3>{c,fork(c,leaf(a)),fork(c,leaf(b))};
 };
 auto choices=[&](auto&& self,T t,int stem)->vector<Word>{
  if(t->mark>=0){Word w{};w[t->mark]=stem;return {w};}
  vector<Word> out;
  for(int a:{1,2,3})if(a!=stem)
   for(auto const& l:self(self,t->left,a))for(auto const& r:self(self,t->right,a^stem)){
    auto z=l;for(int i=0;i<6;i++)z[i]^=r[i];out.push_back(z);
   }
  return out;
 };
 auto pinned=[&](auto&& self,T t,int m,int pin)->int{
  if(t->mark>=0)return (m>>t->mark&1)!=pin;
  int v=4;
  for(int j=0;j<2;j++)v=min(v,(j!=pin)+self(self,t->left,m,j)+self(self,t->right,m,j));
  return v;
 };
 int seeds=0;
 unordered_set<Node,H> track;
 for(auto b:{branches(0,2),branches(2,3)})
  for(auto a:branches(0,1))for(auto t:b){
   auto v=fork(a,t);
   Node w{};
   for(auto const& p:choices(choices,v,1))put(w.colors,code(p));
   for(int m=0;m<64;m++)w.cuts[m]=pinned(pinned,v,m,0);
   if(periodic(w.colors,count(w.colors)))continue;
   auto p=norm(w);assert(set.contains(p));track.insert(p);++seeds;
  }
 assert(track.size()==7);
 cout<<"Literal seed controls "<<seeds<<", canonical "<<track.size()<<endl;
 uint64_t has=0,wide=0,period=0;
 for(auto const&a:set)for(int i=0;i<6;i++){
  Node b=append_leaf(a,i);int n=count(b.colors);
  if(n>512){
   ++wide;
   if(argc==3&&n<1023&&!periodic(b.colors,n))graft.insert(norm(b));
   continue;
  }
  if(periodic(b.colors,n)){++period;continue;}
  if(!set.contains(norm(b))){
   cerr<<"Missing successor "<<i<<" at width "<<n<<endl;return 5;
  }
  ++has;
 }
 if(argc==3){
  assert(!graft.empty());
  vector<Node> v(graft.begin(),graft.end());
  sort(v.begin(),v.end());
  ofstream fw(argv[2],ios::binary);
  for(auto const& b:v) fw.write(reinterpret_cast<char const*>(&b),sizeof b);
  cout<<"Independently regenerated "<<graft.size()<<" eligible grafted states"<<endl;
 }
 cout<<"Checked "<<set.size()<<" states; closed "<<has<<" transitions, oversized "<<wide<<", periodic "<<period<<endl;
}
