#define main original_main
#include "fibre.cpp"
#undef main
using L=long long;
struct CEvent{int i,j; vector<int> e; uint64_t ban=0;};
long long triplehits=0,fullrank=0,oneWit=0,twoWit=0; bool auditWit=false; long long openRank=0; int leftN=0, rightN=0; vector<int> ranking; set<pair<int,int>> projection; size_t targetCount=0;
bool weak(V D, int shape, long long &nodes, bool extra){
 const int n=D.size(); const V O=D;
 auto f=fibres(D);
 vector<int> idx,den;
 for(int z=0;z<729;z++)if(f[z])idx.push_back(z),den.push_back(f[z]);
 vector<CEvent>E;
 // Restrict the candidate majority ranking, not the ambient fibre law.
 array<int,3> ord=shape==2?array<int,3>{0,2,1}:array<int,3>{0,1,2};
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)D[ord[b]]|=1<<ord[a];
 int evt[9][9]; for(auto &a:evt)fill(a,a+9,-1);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  if((O[i]>>j&1)||(O[j]>>i&1))continue;
  V A=O;A[j]|=1<<i;auto g=fibres(A);
  for(int s=0;s<2;s++){
   int x=s?j:i,y=s?i:j;
   if(x<3&&y<3 && (D[x]>>y&1))continue;
   CEvent c{x,y,{}};
   bool possible=false;
   for(int h=0;h<(int)idx.size();h++){
    int a=g[idx[h]];if(s)a=den[h]-a;c.e.push_back(a);
    possible|=3*a>2*den[h];
   }
   if(!possible){D[x]|=1<<y;continue;}
   assert(E.size()<64);
   evt[x][y]=E.size();E.push_back(move(c));
  }
 }
 for(int i=0;i<(int)E.size();i++)for(int j=i+1;j<(int)E.size();j++){
  if(E[i].i==E[j].j&&E[i].j==E[j].i)continue;
  bool possible=false;
  int xa=0,xb=1,ya=0,yb=1;
  for(int h=0;h<(int)idx.size();h++){
   int a=3*E[i].e[h]-2*den[h], b=3*E[j].e[h]-2*den[h];
   if(a>0&&b>0){possible=true;break;}
   if(a>0&&1LL*a*xb>1LL*(-b)*xa)xa=a,xb=-b;
   if(b>0&&1LL*b*yb>1LL*(-a)*ya)ya=b,yb=-a;
  }
  possible|=1LL*xa*ya>1LL*xb*yb;
  if(!possible){E[i].ban|=1ull<<j;E[j].ban|=1ull<<i;}
 }
 // Exact sparse three-event certificates. Cache only triples reached by
 // an otherwise two-event-compatible majority ranking.
 unordered_map<int,bool> tcache;
 auto three=[&](int x,int y,int z)->bool{
  int a[3]={x,y,z};sort(a,a+3);int key=(a[0]*64+a[1])*64+a[2];
  if(auto f=tcache.find(key);f!=tcache.end())return f->second;
  const int scales[][3]={{1,1,1},{2,1,1},{1,2,1},{1,1,2},{3,1,1},{1,3,1},{1,1,3},{2,2,1},{2,1,2},{1,2,2}};
  for(auto &scale:scales){
   bool positive=false;
   for(int h=0;h<(int)idx.size();h++){
    int v=0;for(int i=0;i<3;i++)v+=scale[i]*(3*E[a[i]].e[h]-2*den[h]);
    if(v>0){positive=true;break;}
   }
   if(!positive)return tcache[key]=true;
  }
  return tcache[key]=false;
 };
 bool oneFibre=false;
 if(extra){
  for(int h=0;h<(int)idx.size();h++){
   int c=0;for(auto &x:E)c+=3*x.e[h]>2*den[h];
   int need=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)need+=!((O[i]>>j&1)||(O[j]>>i&1));
   if(c==need){oneFibre=true;break;}
  }
 }
 if(oneFibre){oneWit++;return false;}
 auto dfs=[&](auto&& self, int S,uint64_t ev,uint64_t ban)->bool{
  nodes++;
  if(S==(1<<n)-1){
   fullrank++;
   if(extra)for(uint64_t A=ev;A;A&=A-1)for(uint64_t B=A&(A-1);B;B&=B-1)for(uint64_t C=B&(B-1);C;C&=C-1)
    if(three(__builtin_ctzll(A),__builtin_ctzll(B),__builtin_ctzll(C))){triplehits++;return false;}
   int a=0,b=0;
   for(int u:ranking){
    if(u<leftN)a=a*8+u;
    if(u<3)b=b*8+u;
    if(u>=leftN)b=b*8+(u-leftN+3);
   }
   projection.emplace(a,b);
   return projection.size()>=targetCount;
  }
  for(int x=0;x<n;x++)if(!(S>>x&1)&&!(D[x]&~S)){
   uint64_t add=0,ban2=ban;bool ok=true;
   for(int y=0;y<n;y++)if(S>>y&1){
    int t=evt[y][x];if(t<0)continue;
    if(ban2>>t&1){ok=false;break;}
    add|=1ull<<t;ban2|=E[t].ban;
   }
   if(ok){ranking.push_back(x);bool yes=self(self,S|1<<x,ev|add,ban2);ranking.pop_back();if(yes)return true;}
  }
  return false;
 };
 return !dfs(dfs,0,0,0);
}
int main(int argc,char**argv){
 int k=atoi(argv[1]),cap=atoi(argv[2]);
 ifstream f("major"+to_string(k));int n,m;f>>n>>m;
 vector<V>T(n);vector<set<int>> S(n);
 long long nodes=0,all=0,full=0,con=0,cut=0;
 int mx=0,types=0;
 for(int t=0;t<n;t++){
  int d;f>>d;T[t].resize(d);for(int &v:T[t])f>>v;
  leftN=d;projection.clear();targetCount=SIZE_MAX;
  weak(T[t],k,nodes,false);
  for(auto [a,b]:projection)S[t].insert(a);
  types+=S[t].size();mx=max(mx,(int)S[t].size());
 }
 cout<<"type options "<<types<<" max "<<mx<<endl;
 ofstream o("signature"+to_string(k));
 o<<n<<" "<<m<<"\n";
 for(int t=0;t<n;t++){
  o<<T[t].size()-3<<" "<<S[t].size();for(int x:S[t])o<<" "<<x;o<<"\n";
 }
 for(int i,j;f>>i>>j;){
  if(all>=cap)break;
  all++;targetCount=(size_t)S[i].size()*S[j].size();projection.clear();leftN=T[i].size();
  weak(join(T[i],T[j]),k,nodes,false);
  assert(projection.size()<=targetCount);
  for(auto [a,b]:projection)assert(S[i].count(a)&&S[j].count(b));
  o<<i<<" "<<j<<" "<<projection.size();
  for(auto [a,b]:projection)o<<" "<<a<<" "<<b;
  o<<"\n";
  if(projection.empty())cut++;else if(projection.size()==targetCount)full++;else con++;
 }
 cout<<"branch "<<k<<" checked "<<all<<" empty "<<cut<<" unconstrained "<<full<<" restrictive "<<con<<" DFS "<<nodes<<"\n";
}
