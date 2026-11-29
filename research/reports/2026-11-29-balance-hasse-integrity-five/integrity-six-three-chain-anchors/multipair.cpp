#define main original_main
#include "fibre.cpp"
#undef main
using L=long long;
struct CEvent{int i,j; vector<int> e; uint64_t ban=0;};
bool multipair(V D, long long &nodes){
 const int n=D.size(); const V O=D;
 auto f=fibres(D);
 vector<int> idx,den;
 for(int z=0;z<729;z++)if(f[z])idx.push_back(z),den.push_back(f[z]);
 vector<CEvent>E;
 int evt[9][9]; for(auto &a:evt)fill(a,a+9,-1);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  if((O[i]>>j&1)||(O[j]>>i&1))continue;
  V A=O;A[j]|=1<<i;auto g=fibres(A);
  for(int s=0;s<2;s++){
   int x=s?j:i,y=s?i:j;
   CEvent c{x,y,{}};
   bool possible=false;
   for(int h=0;h<(int)idx.size();h++){
    int a=g[idx[h]];if(s)a=den[h]-a;c.e.push_back(a);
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
 auto dfs=[&](auto&& self, int S,uint64_t ev,uint64_t ban)->bool{
  nodes++;
  if(S==(1<<n)-1)return true;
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
#ifndef MULTIPAIR_AUDIT
int main(int argc,char**argv){
 int maxk=atoi(argv[1]);
 ifstream in("major4");int n,m;in>>n>>m;vector<V>T(n);
 for(int i=0;i<n;i++){int d;in>>d;T[i].resize(d);for(int &v:T[i])in>>v;}
 long long nodes=0,passed=0,cut=0;
 for(int i=0;i<n;i++)if(multipair(T[i],nodes))cout<<"single "<<i<<"\n";
 vector<pair<int,int>> P;
 for(int i,j;in>>i>>j;) {
  if((int)(T[i].size()+T[j].size())>maxk||(maxk<13&&min(T[i].size(),T[j].size())>4))continue;
  P.emplace_back(i,j);
  passed++;
  if(multipair(join(T[i],T[j]),nodes)){cout<<i<<" "<<j<<"\n";cut++;}
 }
 cerr<<"two-type single-containing checked "<<passed<<", cut "<<cut<<", majority DFS nodes "<<nodes<<"\n";
 if(maxk>=13){
  vector<vector<int>> adj(n);
  for(auto [i,j]:P)adj[i].push_back(j);
  mt19937 rng(8472);int tests=0, hits=0;
  for(int z=0;z<80000&&tests<5000;z++){
   auto [i,j]=P[rng()%P.size()];
   auto &A=adj[j];if(A.empty())continue;int k=A[rng()%A.size()];
   if(!binary_search(adj[i].begin(),adj[i].end(),k))continue;
   if(T[i].size()+T[j].size()+T[k].size()>15)continue;
   tests++;
   if(multipair(join(join(T[i],T[j]),T[k]),nodes)){cout<<"triple "<<i<<" "<<j<<" "<<k<<"\n";hits++;}
  }
  cerr<<"triple sample checked "<<tests<<" rows; cut "<<hits<<", total nodes "<<nodes<<endl;
 }
}
#endif
