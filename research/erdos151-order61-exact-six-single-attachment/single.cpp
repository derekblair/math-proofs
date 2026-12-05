#include <bits/stdc++.h>
using namespace std;
struct G {string name;int n;vector<pair<int,int>> e;};
vector<vector<int>> slots(G g){
 vector<int>d(g.n);for(auto [a,b]:g.e) d[a]++,d[b]++;
 vector<vector<int>> out;
 int limit=1;for(int i=0;i<g.n;i++)limit*=7;
 for(int x=0;x<limit;x++){
  int y=x;vector<int> s;
  bool ok=true;
  for(int i=0;i<g.n;i++){
   int r=y%7;y/=7;
   if(r+d[i]<2||r+d[i]>(d[i]==g.n-1?6:3)){ok=false;break;}
   for(int j=0;j<r;j++)s.push_back(i);
  }
  if(ok&&s.size()==6)out.push_back(s);
 }
 return out;
}
vector<vector<int>> choices(G g){
 vector<vector<int>> out;
 for(int c=0;c<(1<<g.e.size());c++){
  vector<int>s;
  for(int a=0;a<(1<<g.n);a++){
   bool ok=true;int j=0;
   for(auto [i,k]:g.e){int v=c>>j++&1;if((a>>i&1)==v&&(a>>k&1)==v)ok=false;}
   if(ok)s.push_back(a);
  }
  out.push_back(s);
 }
 return out;
}
uint64_t cover[64];
int main(){
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if((i&j)==0)cover[i]|=(1ULL<<j);
 vector<G>g={{"P3",3,{{0,1},{1,2}}},{"EI",3,{{0,1}}},{"EE",4,{{0,1},{2,3}}},{"P4",4,{{0,1},{1,2},{2,3}}}};
 for(int k=0;k<4;k++)for(int l=k;l<4;l++){
  long tot=0,bad=0;
  for(auto const& X:slots(g[k]))for(auto Y:slots(g[l]))do{
   for(auto const& A:choices(g[k]))for(auto const& B:choices(g[l])){
    uint64_t ok[2]={};
    for(int t=0;t<2;t++)for(int a:A)for(int b:B){
     int f=0;for(int j=0;j<6;j++) if((a>>X[j]&1)==1-t&&(b>>Y[j]&1)==1-t)f|=1<<j;
     ok[t]|=cover[f];
    }
    tot++;
    for(int j=0;j<64;j++)if((~ok[0]>>j&1)&&(cover[j]&~ok[1])){bad++;break;}
   }
  }while(next_permutation(Y.begin(),Y.end()));
  cout<<g[k].name<<" "<<g[l].name<<" "<<tot<<" "<<bad<<"\n";
  if(bad) return 1;
 }
}
