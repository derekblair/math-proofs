#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Z=uint32_t;
using P=array<int,4>;
int main(){
 U tot=0;int nc=0;int nfree=0;
 for(int j=0;j<6;++j){
    int k,m,o,h;Z full;cin>>k>>full>>o>>h>>m;
    assert(cin&&k==j&&m==768&&o*h==4608&&__builtin_popcount(full)==24);
    vector<Z> M(m);
    vector<int> groups[4];
    for(int i=0;i<m;++i){int r;cin>>r>>M[i];assert(0<=r&&r<4);groups[r].push_back(i);}
    vector<vector<int>> perm(h,vector<int>(m));
    for(auto &p:perm)for(int &i:p)cin>>i;
    unordered_map<Z,vector<pair<int,int>>> first;
    for(int a:groups[0])for(int b:groups[1])if(!(M[a]&M[b]))first[M[a]|M[b]].push_back({a,b});
    U raw=0,ncanon=0;map<int,int> hist;
    for(int c:groups[2])for(int d:groups[3])if(!(M[c]&M[d])){
      auto it=first.find(full^(M[c]|M[d]));
      if(it==first.end())continue;
      for(auto [a,b]:it->second){
        assert(++raw<=3000000);
        P s{a,b,c,d};sort(s.begin(),s.end());
        int stab=0;bool ok=true;
        for(const auto&p:perm){
          P t;
          for(int t0=0;t0<4;++t0)t[t0]=p[s[t0]];
          sort(t.begin(),t.end());
          if(t<s){ok=false;break;}
          stab+=t==s;
        }
        if(!ok)continue;
        ++ncanon;assert(stab>=1&&h%stab==0);++hist[stab];
        if(stab==1){cout<<k;for(int x:s)cout<<' '<<x;cout<<'\n';}
      }
    }
    U check=0;
    for(auto [s,n]:hist)check+=(h/s)*n;
    assert(check==raw);
    tot+=raw*o;nc+=ncanon;nfree+=hist[1];
    cerr<<k<<" raw "<<raw<<" stabilizer "<<h<<" marked "<<ncanon;
    for(auto [s,n]:hist)cerr<<" s"<<s<<'='<<n;
    cerr<<'\n';
 }
 cerr<<"labeled "<<tot<<" marked "<<nc<<" free "<<nfree<<'\n';
 assert(nc==38751);
}
