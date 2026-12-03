#ifndef LAST_GAIN
#define LAST_GAIN 3
#endif
constexpr int V=238;
using Mask=array<uint64_t,4>;
struct Row {Mask m;unsigned t;array<int,16> path;};
struct Pathscan {
 struct Ad {int v;unsigned t;};
 array<vector<Ad>,V> H;
 array<vector<Row>,V> hits;
 Mask seen{};
 unsigned current;
 int end0,end1;
 array<int,17> rightPath{};
 array<int,16> leftPath{};
 vector<int> cycle;
 uint64_t scans=0, rejects=0;
 Pathscan(){
  int next=4,k=0;
  int L[6]={1,1,2,2,1,29},Z[6]={0,0,0,1,1,LAST_GAIN};
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,k++){
   int u=a;
   for(int j=1;j<L[k];j++){add({u,next,0},0);u=next++;}
   add({u,b,Z[k]},0);
  }
 }
 void add(E e,unsigned t){for(int i=0;i<7;i++){
  int u=e[0]*7+i,v=e[1]*7+(i+e[2])%7;
  H[u].push_back({v,t});H[v].push_back({u,t});
 }}
 void del(E e){for(int i=0;i<7;i++){
  int u=e[0]*7+i,v=e[1]*7+(i+e[2])%7;
  assert(H[u].back().v==v&&H[v].back().v==u);
  H[u].pop_back();H[v].pop_back();
 }}
 inline bool h(int v){return seen[v/64]>>(v%64)&1;}
 inline void flip(int v){seen[v/64]^=1ULL<<(v%64);}
 void left(int u,int dep,unsigned used=0,int at=0){
  leftPath[at]=u;
  if(!dep){array<int,16> p{};copy_n(leftPath.begin(),at+1,p.begin());hits[u].push_back({seen,used,p});return;}
  for(auto [v,t]:H[u])if(!h(v)&&v!=end1&&!(t&(used|current))){
    flip(v);left(v,dep-1,used|t,at+1);flip(v);
  }
 }
 template<typename F> bool right(F &trigger,int u,int dep,unsigned used=0,int at=0){
  rightPath[at]=u;
  if(!dep){
   flip(u);
   for(auto const&p:hits[u]) if(!(p.t&used) && !((p.m[0]&seen[0])|(p.m[1]&seen[1])|(p.m[2]&seen[2])|(p.m[3]&seen[3]))){
     unsigned t=p.t|used|current;
     cycle.assign(p.path.begin(),p.path.begin()+at);
     for(int i=at-1;i>=0;i--)cycle.push_back(rightPath[i]);
     if(trigger(t,cycle)){flip(u);return true;}
   }
   flip(u);return false;
  }
  for(auto [v,t]:H[u])if(!h(v)&&v!=end0&&!(t&(used|current))){
    flip(v);bool yes=right(trigger,v,dep-1,used|t,at+1);flip(v);if(yes)return true;
  }
  return false;
 }
 template<typename F> bool check(E e,unsigned t,F trigger){
  ++scans;current=t;
  end0=e[0]*7;end1=e[1]*7+e[2];
  for(int k:{4,8,16,32}){
   for(auto &b:hits)b.clear();
   flip(end0);left(end0,k/2-1);flip(end0);
   flip(end1);bool yes=right(trigger,end1,k/2);flip(end1);
   if(yes){++rejects;return true;}
  }
  return false;
 }
} checker;
