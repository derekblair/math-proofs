#define main original_main
#include "fibre.cpp"
#undef main
using L=long long;
int maxN=0;
int CH[29][29]={};
int cc(int z){
 array<pair<int,int>,3> p={{{z/81,0},{z/9%9,1},{z%9,2}}};sort(p.begin(),p.end());
 return 9*p[0].second+3*p[1].second+p[2].second;
}
array<int,4> gaps(int z,int n){
 array<int,3> p={z/81,z/9%9,z%9};sort(p.begin(),p.end());
 return {p[0],p[1]-p[0]-1,p[2]-p[1]-1,n-1-p[2]};
}
struct CEvent{int i,j; vector<int> e; uint64_t ban=0;};
long long triplehits=0,fullrank=0,oneWit=0,twoWit=0; bool auditWit=false; long long openRank=0;
bool weak(V D, int shape, long long &nodes, bool extra){
 const int n=D.size(); const V O=D;
 auto f=fibres(D);
 vector<int> idx,den;
 vector<vector<pair<int,int>>> W;
 if(!maxN){
  for(int z=0;z<729;z++)if(f[z])idx.push_back(z),den.push_back(f[z]),W.push_back({{z,1}});
 } else {
  int M=maxN-n;
  assert(M>=0&&maxN<=20);
  vector<vector<pair<int,array<int,4>>>> grouped(27);
  for(int z=0;z<729;z++)if(f[z])grouped[cc(z)].emplace_back(z,gaps(z,n));
  for(auto &H:grouped)if(!H.empty())
   for(int a=0;a<=M;a++)for(int b=0;b<=M-a;b++)for(int c=0;c<=M-a-b;c++){
    const int g[]={a,b,c,M-a-b-c};vector<pair<int,int>> R;
    L d0=0;
    for(auto &[z,r]:H){
     int w=1;for(int i=0;i<4;i++) w*=CH[g[i]+r[i]][r[i]];
     d0+=(L)f[z]*w;R.emplace_back(z,w);
    }
    assert(d0>0&&d0<=INT_MAX/16);
    idx.push_back(0);den.push_back(d0);W.push_back(move(R));
   }
 }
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
    int a=0;for(auto [z,w]:W[h])a+=g[z]*w;if(s)a=den[h]-a;c.e.push_back(a);
    possible|=3*a>2*den[h];
   }
   if(!possible){D[x]|=1<<y;continue;}
   if(E.size()==64)return false;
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
   if(auditWit){
    bool witness=false;
    vector<vector<int>> Y;
    for(int h=0;h<(int)idx.size();h++){
     vector<int> A;
     for(uint64_t R=ev;R;R&=R-1)A.push_back(3*E[__builtin_ctzll(R)].e[h]-2*den[h]);
     Y.push_back(move(A));
    }
    for(int h=0;h<(int)idx.size()&&!witness;h++)for(int j=0;j<h&&!witness;j++){
     // Convex mixing of signed *unnormalized* coordinates has the same
     // feasible sign cone as normalized fibres (positive denominator scaling).
     long long Ln=0,Ld=1,Hn=1,Hd=1;
     for(int i=0;i<(int)Y[h].size();i++){
      long long x=Y[h][i],y=Y[j][i];
      if(x<=0&&y<=0){Ln=1;Ld=1;Hn=0;Hd=1;break;}
      if(y<=0&&(-y)*Ld>Ln*(x-y))Ln=-y,Ld=x-y;
      if(x<=0&&y*Hd<Hn*(y-x))Hn=y,Hd=y-x;
      if(Ln*Hd>=Hn*Ld) break;
     }
     witness=Ln*Hd<Hn*Ld;
    }
    if(witness)twoWit++;else openRank++;
   }
   return true;
  }
  for(int x=0;x<n;x++)if(!(S>>x&1)&&!(D[x]&~S)){
   uint64_t add=0,ban2=ban;bool ok=true;
   for(int y=0;y<n;y++)if(S>>y&1){
    int t=evt[y][x];if(t<0)continue;
    if(ban2>>t&1){ok=false;break;}
    add|=1ull<<t;ban2|=E[t].ban;
   }
   if(ok&&self(self,S|1<<x,ev|add,ban2))return true;
  }
  return false;
 };
 return !dfs(dfs,0,0,0);
}
int main(int argc,char**argv){
 for(int i=0;i<=28;i++){
  CH[i][0]=CH[i][i]=1;for(int j=1;j<i;j++)CH[i][j]=CH[i-1][j-1]+CH[i-1][j];
 }
 int k=atoi(argv[1]),cap=atoi(argv[2]);bool extra=argc>3&&atoi(argv[3]);auditWit=argc>4&&atoi(argv[4]);maxN=argc>5?atoi(argv[5]):0;
 ifstream in("major"+to_string(k)+(k==0?"-smooth":""));int n,m;in>>n>>m;assert(in);vector<V>T(n);vector<bool>alive(n);
 long long nodes=0;int cut=0,checked=0,single=0;
 for(int i=0;i<n;i++){int d;in>>d;T[i].resize(d);for(int &v:T[i])in>>v;alive[i]=!weak(T[i],k,nodes,extra);single+=!alive[i];}
 vector<pair<int,int>> P;
 for(int i,j;in>>i>>j;){
  if(!alive[i]||!alive[j]){cut++;continue;}
  if(checked>=cap)break;
  checked++;
  if(weak(join(T[i],T[j]),k,nodes,extra))cut++;else P.emplace_back(i,j);
 }
 cerr<<k<<" edges "<<m<<" checked "<<checked<<" cuts "<<cut<<" single "<<single<<" left "<<P.size()<<" nodes "<<nodes<<" majority leaves "<<fullrank<<" triple hits "<<triplehits<<" one-fibre witness "<<oneWit<<" two-fibre witness "<<twoWit<<" first-rank open "<<openRank<<"\n";
 if(cap<m)return 0;
 ofstream out("weak"+to_string(k)+(extra?"x":"")+(maxN?"-N"+to_string(maxN):""));
 V re(n,-1);int nn=0;
 out<<n-single<<" "<<P.size()<<"\n";
 for(int i=0;i<n;i++)if(alive[i]){re[i]=nn++;out<<T[i].size();for(int v:T[i])out<<" "<<v;out<<"\n";}
 for(auto [i,j]:P)out<<re[i]<<" "<<re[j]<<"\n";
}
