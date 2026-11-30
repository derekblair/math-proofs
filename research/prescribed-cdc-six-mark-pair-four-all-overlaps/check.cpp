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
 assert(argc==5);
 init();
 unordered_set<Node,H> set, graft;
 ifstream in(argv[1],ios::binary);
 Node z;while(in.read(reinterpret_cast<char*>(&z),sizeof z)){
  assert(set.insert(z).second);
  assert(count(z.colors)<=512);
  assert(proj(z)==z);
 }
 assert(in.gcount()==0);
 auto leaf=[](int a){
   Node z{};Word w{};w[a]=1;put(z.colors,code(w));
   for(int m=0;m<64;m++)z.cuts[m]=m>>a&1;
   return z;
 };
 auto mkfork=[](Node const&A,Node const&B){
  Node z{};
  // Phi sends the incoming A to the actual child hue.
  int P[2][4]={{0,2,1,3},{0,3,1,2}};
  take(A.colors,[&](int a){take(B.colors,[&](int b){
    for(int i=0;i<2;i++){
      Word w;for(int j=0;j<6;j++)w[j]=P[i][decoder[a][j]]^P[i^1][decoder[b][j]];
      put(z.colors,code(w));
    }
  });});
  for(int m=0;m<64;m++){
   int w=4;
   for(int pin=0;pin<2;pin++){
    int q=pin?(63^m):m;
    w=min(w,pin+A.cuts[q]+B.cuts[q]);
   }
   z.cuts[m]=w;
  }
  return z;
 };
 auto complete=[&](initializer_list<int> labels){
  unordered_set<Node,H> all;
  vector<Node> cur;
  for(int a:labels)all.insert(leaf(a)),cur.push_back(leaf(a));
  vector<int> layers;
  while(!cur.empty()){
   layers.push_back(cur.size());
   vector<Node> snap(all.begin(),all.end()),nxt;
   for(auto const& a:cur)for(auto const& b:snap){
    auto z=mkfork(a,b);
    if(!periodic(z.colors,count(z.colors))&&all.insert(z).second)nxt.push_back(z);
   }
   cur=move(nxt);
  }
  vector<Node> full;
  for(auto const& z:all)if(all_of(labels.begin(),labels.end(),[&](int a){return z.cuts[1<<a]>0;}))full.push_back(z);
  if(labels.size()==2){assert(all.size()==5);assert(full.size()==3);}
  else{assert(all.size()==118);assert(full.size()==106);assert((layers==vector<int>{3,3,12,58,30,9,3}));}
  return full;
 };
 auto left=complete({0,1});
 unordered_set<Node,H> seeds;
 uint64_t gate=0;
 for(auto layout:{Word{2,3,4,5,0,0},Word{0,2,3,4,0,0},Word{0,1,2,3,0,0}}){
  unordered_set<Node,H> candidates;
  ifstream file(argv[3]);
  string f,d;
  int pre=0;
  while(file>>f>>d){
   if(d[1]=='0'||d[2]=='0'||d[4]=='0'||d[8]=='0')continue;
   uint64_t v=stoull(f,nullptr,16);
   Word p{0,1,2,3,4,5};
   Node first{};
   auto mk=[&](){
    Node a{};
    for(int b=0;b<64;b++)if(v>>b&1){
     Word x{uint8_t(b&3),uint8_t(b>>2&3),uint8_t(b>>4&3),uint8_t(1^(b&3)^(b>>2&3)^(b>>4&3)),0,0};
     Word y{};for(int j=0;j<4;j++)y[layout[j]]=x[p[j]];
     put(a.colors,code(y));
    }
    for(int m=0;m<64;m++){
     int q=0;for(int i=0;i<4;i++)if(m>>layout[i]&1)q|=1<<p[i];
     a.cuts[m]=d[q]-'0';
    }
    return a;
   };
   first=mk();
   if(periodic(first.colors,count(first.colors)))continue;
   ++pre;
   do{candidates.insert(mk());}while(next_permutation(p.begin(),p.begin()+4));
  }
  assert(pre==1884&&candidates.size()==37352);
  int layoutGate=0,nlo=1024,nhi=0;
  for(auto const&a:left)for(auto const&b:candidates){
    auto z=mkfork(a,b);int n=count(z.colors);
    if(periodic(z.colors,n))continue;
    ++gate;++layoutGate;nlo=min(nlo,n);nhi=max(nhi,n);
    auto nk=norm(proj(z));
    if(!set.empty())assert(set.contains(nk));seeds.insert(nk);
  }
  cout<<"Literal layout "<<int(layout[0])<<int(layout[1])<<int(layout[2])<<int(layout[3])<<" live "<<layoutGate<<" width "<<nlo<<".."<<nhi<<endl;
 }
 assert(gate==205373&&seeds.size()==7424);
 cout<<"Independent exact four labelled 37352, live seeds "<<gate<<", canonical "<<seeds.size()<<endl;
 // Independent cross-check of projection on a separate full-cut
 // archive: retained-cap update and actual 64-entry update agree.
 ifstream full(argv[4],ios::binary);
 uint64_t raw=0,checked=0;
 unordered_set<Node,H> distinct;
 Node w;
 while(full.read(reinterpret_cast<char*>(&w),sizeof w)){
  ++raw;
  Node a=proj(w);distinct.insert(a);
  assert(set.empty()||set.contains(norm(a)));
  for(int i=0;i<6;i++){
   assert(proj(append_leaf(w,i))==proj(append_leaf(a,i)));
   ++checked;
  }
 }
 assert(raw==102809&&distinct.size()==49550&&checked==616854);
 cout<<"Projection cross-test "<<raw<<" full states, "<<distinct.size()<<" projected rows, "<<checked<<" exact append comparisons"<<endl;
 if(set.empty())return 0;
 uint64_t has=0,wide=0,period=0;
 for(auto const&a:set)for(int i=0;i<6;i++){
  Node b=proj(append_leaf(a,i));int n=count(b.colors);
  if(n>512){
   ++wide;
   if(argc>=4&&n<1023&&!periodic(b.colors,n))graft.insert(norm(b));
   continue;
  }
  if(periodic(b.colors,n)){++period;continue;}
  if(!set.contains(norm(b))){
   cerr<<"Missing successor "<<i<<" at width "<<n<<endl;return 5;
  }
  ++has;
 }
 if(argc>=4){
  assert(!graft.empty());
  vector<Node> v(graft.begin(),graft.end());
  sort(v.begin(),v.end());
  ofstream fw(argv[2],ios::binary);
  for(auto const& b:v) fw.write(reinterpret_cast<char const*>(&b),sizeof b);
  cout<<"Independently regenerated "<<graft.size()<<" eligible grafted states"<<endl;
 }
 cout<<"Checked "<<set.size()<<" states; closed "<<has<<" transitions, oversized "<<wide<<", periodic "<<period<<endl;
}
