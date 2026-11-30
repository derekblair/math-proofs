#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
using W=uint64_t;
int pop(int& m){int i=__builtin_ctz(m); m&=m-1;return i;}
int clqNodes=0;
V join(const V& a,const V& b){
 V p=a;
 auto lift=[&](int m){return (m&15)|((m&~15)<<(a.size()-4));};
 for(int i=0;i<4;i++)p[i]|=lift(b[i]);
 for(int i=4;i<(int)b.size();i++)p.push_back(lift(b[i]));
 for(int k=0;k<(int)p.size();k++)for(int i=0;i<(int)p.size();i++)if(p[i]>>k&1)p[i]|=p[k];
 return p;
}
bool vg(const V& d){
 int n=d.size();
 V u(n);
 for(int i=0;i<n;i++)for(int m=d[i];m;)u[pop(m)]|=1<<i;
 auto chain=[&](int m){
  for(int q=m;q;){int j=pop(q);if(m&~(d[j]|u[j]|1<<j))return false;}
  return true;
 };
 for(int i=4;i<n;i++)for(int j=i+1;j<n;j++)
  if(!((d[i]|u[i])>>j&1) && ((d[i]^d[j])&15)==0 && ((u[i]^u[j])&15)==0){
   if(d[i]==d[j]&&chain(u[i]&~u[j])&&chain(u[j]&~u[i]))return true;
   if(u[i]==u[j]&&chain(d[i]&~d[j])&&chain(d[j]&~d[i]))return true;
  }
 return false;
}
struct Fibre{int den=0;array<unsigned,28> num{};};
struct Oriented{int x,y;V counts;W bans=0;};
long long leafN=0,rankNodes=0,totalPairs=0;
void project_order(const V& O,const array<int,4>& pi,int split, vector<pair<int,int>>&out){
 const int n=O.size(), full=(1<<n)-1;
 vector<pair<int,int>> ir;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(O[i]>>j&1)&&!(O[j]>>i&1))ir.emplace_back(i,j);
 unordered_map<int,Fibre> F;
 int positions[8]={};
 auto dfs=[&](auto&& self,int S,int o,int t)->void{
  if(S==full){
   ++leafN;
   Fibre& a=F[o];a.den++;
   for(size_t z=0;z<ir.size();z++)a.num[z]+=positions[ir[z].first]<positions[ir[z].second];
   return;
  }
  for(int m=full^S;m;){
   int i=pop(m);
   if(O[i]&~S)continue;
   positions[i]=t;
   self(self,S|1<<i,o|(i<4?t<<(3*i):0),t+1);
  }
 };
 dfs(dfs,0,0,0);
 V D=O,den;
 for(int t=1;t<4;t++)D[pi[t]]|=1<<pi[t-1];
 vector<Oriented>E;
 int eidx[8][8];for(auto &r:eidx)fill(r,r+8,-1);
 for(auto& [o,f]:F)den.push_back(f.den);
 for(size_t z=0;z<ir.size();z++){
  const auto [i,j]=ir[z];
  for(int s=0;s<2;s++){
   int x=s?j:i,y=s?i:j;
   Oriented e{x,y,{}};
   bool ok=false;
   for(auto &[o,f]:F){
    int a=s?f.den-f.num[z]:f.num[z];
    const int d=3*a-2*f.den;
    e.counts.push_back(d); if(d>0)ok=true;
   }
   if(!ok){D[x]|=1<<y;continue;}
   eidx[x][y]=E.size();E.push_back(move(e));
  }
 }
 assert(E.size()<=56);
 for(size_t i=0;i<E.size();i++)for(size_t j=i+1;j<E.size();j++){
  if(E[i].x==E[j].y&&E[i].y==E[j].x)continue;
  bool ok=false;
  int xa=0,xb=1,ya=0,yb=1;
  for(size_t h=0;h<den.size();h++){
   int a=E[i].counts[h],b=E[j].counts[h];
   if(a>0&&b>0){ok=true;break;}
   if(a>0&&1LL*a*xb>1LL*(-b)*xa)xa=a,xb=-b;
   if(b>0&&1LL*b*yb>1LL*(-a)*ya)ya=b,yb=-a;
  }
  ok|=1LL*xa*ya>1LL*xb*yb;
  if(!ok){E[i].bans|=W(1)<<j;E[j].bans|=W(1)<<i;}
 }
 auto order=[&](auto&& self,int S,W blocked,int a,int b)->void{
  ++rankNodes;
  if(S==full){out.emplace_back(a,b);return;}
  for(int m=full^S;m;){
   int i=pop(m);
   if(D[i]&~S)continue;
   W B=blocked;bool ok=true;
   for(int q=S;q;){int j=pop(q),t=eidx[j][i];
    if(t>=0){if(B>>t&1){ok=false;break;}B|=E[t].bans;}
   }
   if(ok)self(self,S|1<<i,B,i<split?(a<<3)|i:a,
     i<4?(b<<3)|i:i>=split?(b<<3)|(i-split+4):b);
  }
 };
 order(order,0,0,0,0);
 sort(out.begin(),out.end());
 out.erase(unique(out.begin(),out.end()),out.end());
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 array<int,4> pi;int v=0;for(int i=0;i<4;i++){pi[i]=atoi(argv[2+i]);v|=1<<pi[i];}assert(v==15);
 int n;if(!(cin>>n))return 2;
 vector<V> P(n);
 for(auto& p:P){int r;cin>>r;assert(r==5||r==6);p.resize(r);for(auto &x:p)cin>>x;}
 ifstream edges(argv[1]);assert(edges);
 vector<vector<pair<int,int>>> opt(n);
 cout<<n<<'\n';
 for(int a=0;a<n;a++){
  project_order(P[a],pi,P[a].size(),opt[a]);
  assert(opt[a].size()<=30);
  cout<<opt[a].size();
  for(auto [x,y]:opt[a])cout<<' '<<x;
  cout<<'\n';
 }
 int pairs=0,empty=0,kept=0,multi=0;
 for(int a,b;edges>>a>>b;){
  assert(0<=a&&a<b&&b<n);
  if(opt[a].empty()||opt[b].empty())continue;
  ++pairs;
  vector<pair<int,int>> out;
  project_order(join(P[a],P[b]),pi,P[a].size(),out);
  if(out.empty()){++empty;continue;}
  if(out.size()!=opt[a].size()*opt[b].size())++multi;
  for(auto [x,y]:out){
   assert(binary_search(opt[a].begin(),opt[a].end(),pair{x,opt[a][0].second}));
   assert(binary_search(opt[b].begin(),opt[b].end(),pair{y,opt[b][0].second}));
  }
  ++kept;
  cout<<a<<' '<<b<<' '<<out.size();
  for(auto [x,y]:out)cout<<' '<<x<<' '<<y;
  cout<<'\n';
 }
 cout.flush();
 cerr<<"type pairs "<<pairs<<" empty "<<empty<<" kept "<<kept<<" restrictive "<<multi
     <<" fibres "<<leafN<<" ranking nodes "<<rankNodes<<endl;
}
