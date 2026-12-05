#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using U=unsigned __int128;
int a[13][9], adj[117][117], s[9];
unsigned pass[117][13];
vector<U> sol;
void enumc(int d,array<unsigned,9> masks,U rows){
 if(d==9){ sol.push_back(rows); return; }
 for(unsigned w=masks[d];w;w&=w-1){
  int i=__builtin_ctz(w), x=a[s[d]][i];
  auto z=masks; bool ok=true;
  for(int j=d+1;j<9;j++){z[j]&=pass[x][s[j]]; if(!z[j]){ok=false;break;}}
  if(ok) enumc(d+1,z,rows|U(1)<<(9*d+i));
 }
}
vector<U> col[81];
bool cover(U r){
 if(!r)return true;
 vector<U> best;
 bool first=true;
 for(int j=0;j<81;j++)if(r>>j&1){
  vector<U> z;
  for(auto a : col[j])if((a&r)==a)z.push_back(a);
  if(z.empty())return false;
  if(first || z.size()<best.size()){first=false;best=move(z);}
  if(best.size()==1)break;
 }
 for(auto a:best)if(cover(r^a))return true;
 return false;
}
int main(){
 for(auto &x:a)for(int &i:x)cin>>i;
 for(auto &x:adj)for(int &i:x)cin>>i;
 for(int x=0;x<117;x++)for(int j=0;j<13;j++)for(int i=0;i<9;i++)pass[x][j]|=unsigned(!adj[x][a[j][i]])<<i;
 int nonempty=0,covers=0,large=0; map<size_t,int> hist;
 for(int mask=0;mask<8192;mask++)if(__builtin_popcount(unsigned(mask))==4){
  int k=0;for(int j=0;j<13;j++)if(!(mask>>j&1))s[k++]=j;
  assert(k==9);
  sol.clear();
  array<unsigned,9> opts;opts.fill(511);
  enumc(0,opts,0);
  for(U z:sol){cout<<"COLUMN "<<mask;for(int d=0;d<9;d++)for(int i=0;i<9;i++)if(z>>(9*d+i)&1)cout<<" "<<a[s[d]][i];cout<<'\n';}
  hist[sol.size()]++;
  nonempty+=!sol.empty();
  if(sol.size()<9)continue;
  large++; for(auto &c:col)c.clear();
  for(auto r:sol)for(int j=0;j<81;j++)if(r>>j&1)col[j].push_back(r);
  if(cover((U(1)<<81)-1)){ cout<<"COVER "<<mask<<" "<<sol.size()<<'\n';covers++; }
 }
 cout<<"nonempty "<<nonempty<<" large "<<large<<" covers "<<covers<<" histogram ";
 for(auto [count,masks]:hist)cout<<count<<":"<<masks<<" ";cout<<'\n';
}
