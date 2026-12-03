constexpr int V=238;
using Bits=array<uint64_t,4>;
struct Pathscan {
 struct Row {Bits b;};
 array<array<int,3>,V> adj{};
 array<int,V> deg{};
 array<vector<Row>,V> heads;
 Bits marked{};
 int source,goal;
 uint64_t scans=0,rejects=0;
 vector<int> cycle;
 Pathscan(){
  int u=4;
  constexpr int L[6]={1,1,2,2,1,29},g[6]={0,0,0,1,1,3};
  int z=0;
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,z++){
   int at=a;
   for(int j=1;j<L[z];j++){add({at,u,0});at=u++;}
   add({at,b,g[z]});
  }
 }
 void build(E e,bool put){
  auto [a,b,s]=e;
  for(int i=0;i<7;i++){
   int x=7*a+i,y=7*b+(i+s)%7;
   if(put){assert(deg[x]<3&&deg[y]<3);adj[x][deg[x]++]=y;adj[y][deg[y]++]=x;}
   else {assert(adj[x][--deg[x]]==y&&adj[y][--deg[y]]==x);}
  }
 }
 void add(E e){build(e,true);}
 void del(E e){build(e,false);}
 bool contains(int v)const{return marked[v>>6]>>(v&63)&1;}
 void flip(int v){marked[v>>6]^=1ULL<<(v&63);}
 void visit_first(int u,int l){
  if(!l){heads[u].push_back({marked});return;}
  for(int j=0;j<deg[u];j++){
   int v=adj[u][j];if(v==goal||contains(v))continue;
   flip(v);visit_first(v,l-1);flip(v);
  }
 }
 bool visit_second(int u,int l){
  if(!l){
   flip(u);
   bool found=false;
   for(auto const &r:heads[u]){
    if((r.b[0]&marked[0])|(r.b[1]&marked[1])|(r.b[2]&marked[2])|(r.b[3]&marked[3]))continue;
    found=true;break;
   }
   flip(u);return found;
  }
  for(int j=0;j<deg[u];j++){
   int v=adj[u][j];if(v==source||contains(v))continue;
   flip(v);bool found=visit_second(v,l-1);flip(v);if(found)return true;
  }
  return false;
 }
 bool check(E e){
  ++scans;
  // Start at the other endpoint, and reverse the two half lengths.
  source=7*e[1]+e[2];goal=7*e[0];
  for(int length:{8,16,4,32}){
   for(auto &q:heads)q.clear();
   flip(source);visit_first(source,length/2);flip(source);
   flip(goal);bool found=visit_second(goal,length/2-1);flip(goal);
   if(found){++rejects;return true;}
  }
  return false;
 }
} checker;
