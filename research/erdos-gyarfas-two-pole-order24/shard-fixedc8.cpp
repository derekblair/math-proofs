#include <bits/stdc++.h>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
using namespace std;
static_assert(sizeof(unsigned)==4);
int n;
constexpr int MAX=24;
struct T { array<unsigned, MAX> a{}; int u=0,v=0; };
constexpr int SEEDS[4][8]={{0,1,0,2,1,2,-1,-1},{0,1,0,2,1,3,-1,-1},{0,2,0,3,1,2,1,4},{0,2,0,3,1,4,1,5}};
T seed(int i){T t;t.u=2;t.v=3;for(int j=0;j<8&&SEEDS[i][j]>=0;j+=2){int u=SEEDS[i][j],v=SEEDS[i][j+1];t.a[u]|=1u<<v;t.a[v]|=1u<<u;}return t;}
bool c4(const T&t,int u,int v){
 unsigned x=t.a[u]&~(1u<<v);
 while(x){int y=__builtin_ctz(x);x&=x-1;if(t.a[y]&t.a[v]&~(1u<<u))return true;}return false;
}
bool cycle(const T&t,int st,int v,unsigned used,int rem){
 if(rem==0)return t.a[v]&(1u<<st);
 unsigned N=t.a[v]&~used&~((1u<<st)-1);
 while(N){int u=__builtin_ctz(N);N&=N-1;if(cycle(t,st,u,used|(1u<<u),rem-1))return true;}return false;
}
template<int R> inline bool c8fixed(const T&t,int v,int end,unsigned used){
 if constexpr(R==2)return t.a[v]&t.a[end]&~used;
 else {
  unsigned N=t.a[v]&~used;
  while(N){int w=__builtin_ctz(N);N&=N-1;if(c8fixed<R-1>(t,w,end,used|(1u<<w)))return true;}
  return false;
 }
}
bool excess(const T&t,int v){
 if(__builtin_popcount(t.a[v])<4)return false;
 unsigned left=t.a[v];
 while(left){int w=__builtin_ctz(left);left&=left-1;if(__builtin_popcount(t.a[w])>=4)return true;}return false;
}
// Return valid children in the reference's exclusion-first order. The labels
// are edge decisions or row advance, and make the frontier provenance explicit.
int children(const T&t,T (&out)[2],char (&tag)[2]){
 int u=t.u,v=t.v;
 if(u==n)return 0;
 int deg=__builtin_popcount(t.a[u]),req=u<2?2:3;
 if(deg+(n-v)<req)return 0;
 if(v==n){
  if(deg<req||(u<2&&deg!=2))return 0;
  out[0]=t;out[0].u=u+1;out[0].v=u+2;tag[0]='r';return 1;
 }
 out[0]=t;out[0].v=v+1;tag[0]='0';
 const unsigned processed=(1u<<u)-1;
 for(int w=u+1;w<v;w++){
  if((t.a[w]&processed)==(t.a[v]&processed)&&!(t.a[u]&(1u<<w)))return 1;
 }
 if((u<2&&deg>=2)||(v<2&&__builtin_popcount(t.a[v])>=2)||c4(t,u,v)||c8fixed<7>(t,u,v,(1u<<u)|(1u<<v)))return 1;
 out[1]=out[0];out[1].a[u]|=1u<<v;out[1].a[v]|=1u<<u;
 if(excess(out[1],u)||excess(out[1],v))return 1;
 tag[1]='1';return 2;
}
template<class F> void atomic_write(const string& path,F f){
 string temp=path+".tmp."+to_string(getpid());
 {ofstream o(temp);if(!o)throw runtime_error("open "+temp);f(o);o.flush();if(!o)throw runtime_error("write "+temp);}
 int fd=open(temp.c_str(),O_RDONLY);if(fd<0||fsync(fd))throw runtime_error("sync "+temp);
 close(fd);
 if(rename(temp.c_str(),path.c_str()))throw runtime_error("rename "+path);
 auto dir=filesystem::path(path).parent_path().string();if(dir.empty())dir=".";
 fd=open(dir.c_str(),O_RDONLY|O_DIRECTORY);if(fd<0||fsync(fd))throw runtime_error("sync "+dir);
 close(fd);
}
void write_t(ostream&o,const T&t){
 o<<t.u<<' '<<t.v;for(int i=0;i<n;i++)o<<' '<<t.a[i];o<<'\n';
}
T read_t(istream&i){
 T t;if(!(i>>t.u>>t.v))throw runtime_error("truncated cursor coords");
 for(int v=0;v<n;v++)if(!(i>>t.a[v]))throw runtime_error("truncated cursor state");
 return t;
}
struct Tagged {T t;int s;string p;};
struct Frontier {vector<Tagged> fs;uint64_t expanded;};
Frontier prepare(size_t target){
 deque<Tagged> pending; vector<Tagged> terminal;uint64_t expanded=0;
 for(int j=0;j<4;j++)pending.push_back({seed(j),j,"_"});
 while(!pending.empty()&&pending.size()+terminal.size()<target){
  auto t=move(pending.front());pending.pop_front();
  if(t.t.u==n){terminal.push_back(move(t));continue;}
  T out[2];char tag[2];int k=children(t.t,out,tag);expanded++;
  for(int i=0;i<k;i++)pending.push_back({out[i],t.s,t.p+tag[i]});
 }
 vector<Tagged> out=move(terminal);
 for(auto&t:pending)out.push_back(move(t));
 sort(out.begin(),out.end(),[](const Tagged&a,const Tagged&b){return tie(a.s,a.p)<tie(b.s,b.p);});
 return {move(out),expanded};
}
struct Progress {
 uint64_t slices=0,nodes=0,leaves=0;bool found=false;T witness;
 vector<T> work;
};
string rootpath(const string&dir,int id){return dir+"/roots/"+to_string(id);}
string curpath(const string&dir,int id){return dir+"/cursors/"+to_string(id);}
void init(const string& dir,size_t target){
 if(filesystem::exists(dir+"/manifest"))throw runtime_error("manifest already initialized");
 filesystem::create_directories(dir+"/roots");filesystem::create_directories(dir+"/cursors");
 auto F=prepare(target);
 for(size_t i=0;i<F.fs.size();i++)atomic_write(rootpath(dir,i),[&](ostream&o){write_t(o,F.fs[i].t);});
 atomic_write(dir+"/manifest",[&](ostream&o){
  o<<"eg-shards-v1 "<<n<<' '<<target<<' '<<F.fs.size()<<' '<<F.expanded<<'\n';
  for(size_t i=0;i<F.fs.size();i++)o<<i<<' '<<F.fs[i].s<<' '<<F.fs[i].p<<'\n';
 });
 cout<<"INIT "<<n<<' '<<F.fs.size()<<' '<<F.expanded<<'\n';
}
void audit(const string& dir){
 ifstream m(dir+"/manifest");string magic;size_t want,len;uint64_t ex;int nn;
 if(!(m>>magic>>nn>>want>>len>>ex)||magic!="eg-shards-v1"||nn!=n)throw runtime_error("bad manifest");
 auto F=prepare(want);
 if(len!=F.fs.size()||ex!=F.expanded)throw runtime_error("nonreproducible coverage");
 for(size_t i=0;i<len;i++){
  size_t id;int s;string p;
  if(!(m>>id>>s>>p)||id!=i||s!=F.fs[i].s||p!=F.fs[i].p)throw runtime_error("frontier locator mismatch");
  if(i&&s==F.fs[i-1].s&&(p.starts_with(F.fs[i-1].p)))throw runtime_error("duplicate/ancestor frontier");
  ifstream r(rootpath(dir,i));T t=read_t(r);string tail;
  if(t.u!=F.fs[i].t.u||t.v!=F.fs[i].t.v||t.a!=F.fs[i].t.a||r>>tail)throw runtime_error("frontier state mismatch");
 }
 string tail;if(m>>tail)throw runtime_error("extra manifest");
 cout<<"AUDIT "<<n<<' '<<len<<' '<<ex<<'\n';
}
Progress read_cur(const string&dir,int id){
 Progress p;ifstream c(curpath(dir,id));
 if(!c){ifstream r(rootpath(dir,id));p.work.push_back(read_t(r));return p;}
 string tag;int nn,ii;size_t sz;
 if(!(c>>tag>>nn>>ii>>p.slices>>p.nodes>>p.leaves>>sz>>p.found)||tag!="eg-cursor-v1"||nn!=n||ii!=id)throw runtime_error("bad cursor header");
 if(p.found)p.witness=read_t(c);
 for(size_t j=0;j<sz;j++)p.work.push_back(read_t(c));
 string tail;if(c>>tail)throw runtime_error("extra cursor");
 return p;
}
void run(const string&dir,int id,uint64_t budget){
 string lock=curpath(dir,id)+".lock";
 int fd=open(lock.c_str(),O_RDWR|O_CREAT,0600);if(fd<0||flock(fd,LOCK_EX|LOCK_NB))throw runtime_error("shard already running/lock unavailable");
 Progress p=read_cur(dir,id);
 if(!p.found&&!p.work.empty()){
  auto before=p.nodes;
  while(!p.work.empty()&&!p.found&&p.nodes-before<budget){
   T t=p.work.back();p.work.pop_back();p.nodes++;
   if(t.u==n){
    p.leaves++;
    bool bad=false;
    for(int i=0;i<n&&!bad;i++)bad=(n>=8&&cycle(t,i,i,1u<<i,7))||(n>=16&&cycle(t,i,i,1u<<i,15));
    if(!bad){p.found=true;p.witness=t;}
   }else{
    T out[2];char tag[2];int k=children(t,out,tag);
    for(int i=k-1;i>=0;i--)p.work.push_back(out[i]);
   }
  }
  p.slices++;
  atomic_write(curpath(dir,id),[&](ostream&o){
   o<<"eg-cursor-v1 "<<n<<' '<<id<<' '<<p.slices<<' '<<p.nodes<<' '<<p.leaves<<' '<<p.work.size()<<' '<<p.found<<'\n';
   if(p.found)write_t(o,p.witness);
   for(auto&t:p.work)write_t(o,t);
  });
 }
 cout<<(p.found?"FOUND":p.work.empty()?"DONE":"PART")<<' '<<id<<' '<<p.slices<<' '<<p.nodes<<' '<<p.leaves<<' '<<p.work.size()<<'\n';
 if(p.found){
  cout<<"EDGES";
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(p.witness.a[i]&(1u<<j))cout<<' '<<i<<'-'<<j;
  cout<<'\n';
 }
 close(fd);
 if(p.found)exit(1);
}
int main(int argc,char**argv){
 try{
  if(argc<4)return 2;
  string action=argv[1],dir=argv[3];n=stoi(argv[2]);if(n<6||n>MAX)return 2;
  if(action=="init"&&argc==5){auto k=stoull(argv[4]);if(k<4)return 2;init(dir,k);}
  else if(action=="audit"&&argc==4)audit(dir);
  else if(action=="run"&&argc==6){auto budget=stoull(argv[5]);if(!budget)return 2;run(dir,stoi(argv[4]),budget);}
  else return 2;
 }catch(const exception&e){cerr<<e.what()<<'\n';return 3;}
}
