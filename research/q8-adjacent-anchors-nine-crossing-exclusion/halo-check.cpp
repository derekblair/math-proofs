#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <sstream>
#include <vector>
using namespace std;
struct Row{int lo,hi,a,b;vector<array<int,2>> terms;};
struct Solver{
 vector<Row> r;
 vector<vector<array<int,2>>> adj;
 vector<int> b,trail,pending,tot;
 vector<char> queued;
 long long visits=0;
 int set_(int j,int x) {
  if(b[j]>=0)return b[j]==x;
  b[j]=x;trail.push_back(j);
  for(auto [i,c]:adj[j]){
   r[i].a+=c*x-min(c,0);r[i].b+=c*x-max(c,0);
   if(!queued[i]){queued[i]=1;pending.push_back(i);}
  }
  return 1;
 }
 void reset(size_t t){
  pending.clear();fill(queued.begin(),queued.end(),0);
  while(trail.size()>t){int j=trail.back(),x=b[j];trail.pop_back();
   for(auto [i,c]:adj[j]){r[i].a-=c*x-min(c,0);r[i].b-=c*x-max(c,0);}
   b[j]=-1;
  }
 }
 bool prop(){
  for(size_t z=0;z<pending.size();++z){
   int i=pending[z];queued[i]=0;
   auto &rr=r[i];
   if(rr.a>rr.hi||rr.b<rr.lo)return false;
   for(auto [j,c]:rr.terms)if(b[j]<0){
    int smin=min(c,0),smax=max(c,0);
    if(rr.a-smin>rr.hi||rr.b-smax<rr.lo){if(!set_(j,1))return false;}
    else if(rr.a-smin+c>rr.hi||rr.b-smax+c<rr.lo){if(!set_(j,0))return false;}
   }
  }
  pending.clear();return true;
 }
 bool dfs(){
  ++visits;size_t start=trail.size();
  if(!prop()){reset(start);return false;}
  int j=-1;long long best=-1;
  for(int i=0;i<(int)b.size();++i)if(b[i]<0&&tot[i]>best){j=i;best=tot[i];}
  if(j<0){
   for(auto &h:r)assert(h.a==h.b&&h.lo<=h.a&&h.a<=h.hi);
   return true;
  }
  size_t root=trail.size();
  for(int x:{1,0}){set_(j,x);if(dfs())return true;reset(root);}
  reset(start);
  return false;
 }
 Solver(istream& in){
  int n,m;in>>n>>m;assert(n>0&&m>0);
  b.assign(n,-1); tot.assign(n,0);adj.resize(n);r.resize(m);queued.assign(m,1);pending.resize(m);
  iota(pending.begin(),pending.end(),0);
  for(int i=0;i<m;i++){
   auto &q=r[i];int k;in>>q.lo>>q.hi>>k;q.a=q.b=0;
   while(k--){int j,c;in>>j>>c;assert(c!=0 && j>=0 && j<n);
    q.terms.push_back({j,c});adj[j].push_back({i,c});
    q.a+=min(c,0);q.b+=max(c,0);
   }
   vector<int> seen;for(auto [j,c]:q.terms){tot[j]+=1+max(0,12-int(q.terms.size()));seen.push_back(j);}
  sort(seen.begin(),seen.end());assert(adjacent_find(seen.begin(),seen.end())==seen.end());
  }
  assert(in);
 }
};
int main(int argc,char**argv){
 if(argc==1){
  mt19937 rand(1253);int yes=0,no=0;
  for(int t=0;t<2000;t++){
   int n=1+rand()%9,m=1+rand()%15;
   vector<vector<int>> A(m,vector<int>(n));vector<int> L(m),U(m);
   stringstream x;
   x<<n<<" "<<m<<"\n";
   for(int i=0;i<m;i++){
    L[i]=int(rand()%15)-9;U[i]=L[i]+rand()%19;
    vector<array<int,2>> row;
    for(int j=0;j<n;j++){
     A[i][j]=int(rand()%7)-3;
     if(A[i][j]!=0)row.push_back({j,A[i][j]});
    }
    x<<L[i]<<" "<<U[i]<<" "<<row.size();
    for(auto [j,c]:row)x<<" "<<j<<" "<<c;
    x<<"\n";
   }
   bool brute=false;
   for(int v=0;v<(1<<n);v++){
    bool ok=true;
    for(int i=0;i<m;i++){
     int val=0;for(int j=0;j<n;j++)if(v>>j&1)val+=A[i][j];
     if(val<L[i]||val>U[i]){ok=false;break;}
    }
    if(ok){brute=true;break;}
   }
   Solver s(x);assert(s.dfs()==brute);
   if(brute)yes++;else no++;
  }
  assert(yes>0&&no>0);
  cout<<"signed bounded integer fixtures "<<yes<<" "<<no<<endl;return 0;
 }
 long long n=0;
 for(int i=1;i<argc;i++){
  ifstream in(argv[i]);Solver s(in);
  bool ok=s.dfs();n+=s.visits;
  cout<<argv[i]<<" "<<ok<<" "<<s.visits<<endl;
  if(ok)return 1;
 }
 cout<<"TOTAL "<<argc-1<<" "<<n<<endl;
}
