#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <set>
using namespace std;
vector<vector<int>> ar, ac;
vector<uint8_t> used, bits, rem;
vector<int> stack_;
set<vector<int>> sol;
long long nodes=0;int maxwt;
void select(int c){used[c]=1; for(auto r:ac[c]){bits[r]^=1;--rem[r];}stack_.push_back(c);}
void undo(int c){stack_.pop_back();for(auto r:ac[c]){bits[r]^=1;++rem[r];}used[c]=0;}
void forbid(int c){used[c]=1; for(auto r:ac[c])--rem[r];}
void allow(int c){used[c]=0; for(auto r:ac[c])++rem[r];}
void dfs(){
 ++nodes;int row=-1,m=255;
 for(int r=0;r<(int)ar.size();++r)if(bits[r]&&rem[r]<m){m=rem[r];row=r;if(!m)return;}
 if(row<0){auto s=stack_;sort(s.begin(),s.end());sol.insert(s);return;}
 if(stack_.size()>=size_t(maxwt))return;
 // Every remaining selected variable toggles at most max-col checks. A sharper
 // safe bound is a greedy set of rows with mutually disjoint free column lists.
 int lb=0; array<uint8_t,1024> mark{};
 for(int r=0;r<(int)ar.size();++r)if(bits[r]){
  bool disjoint=true;
  for(auto c:ar[r])if(!used[c]&&mark[c]){disjoint=false;break;}
  if(disjoint){++lb;if(stack_.size()+lb>7)return;for(auto c:ar[r])if(!used[c])mark[c]=1;}
 }
 vector<int> done;
 for(auto c:ar[row])if(!used[c]){
  select(c);dfs();undo(c);forbid(c);done.push_back(c);
 }
 for(auto c:done)allow(c);
}
int main(int argc,char **argv){if(argc!=2)return 2;maxwt=stoi(argv[1]);int n,r;cin>>n>>r;ar.resize(r);ac.resize(n);used.resize(n);bits.resize(r);rem.resize(r);
 for(int i=0;i<r;++i){int k;cin>>k;rem[i]=k;while(k--){int c;cin>>c;ar[i].push_back(c);ac[c].push_back(i);}}
 for(int c=0;c<n;++c){select(c);dfs();undo(c);forbid(c);}
 cerr<<"nodes "<<nodes<<" minimal-candidate "<<sol.size()<<"\n";
 for(auto s:sol){cout<<s.size();for(auto c:s)cout<<" "<<c;cout<<"\n";}
}
