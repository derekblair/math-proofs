#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I=__uint128_t;
void req(bool ok){if(!ok)throw runtime_error("invalid census");}
int d(int a,int b){return popcount(unsigned(a^b));}
int pressure(const vector<int>& S){
 array<int,256> c{};
 for(int x:S)for(int j=0;j<8;j++)c[x^(1<<j)]++;
 int p=0;for(int i:c)p+=i/2;return p;
}
int main(int argc,char**argv){
 req(argc>=2);
 int id,idx,goal,n,ng;req(bool(cin>>id>>idx>>goal>>n));
 vector<int> W(n);
 for(int& x:W)req(bool(cin>>x));
 req(bool(cin>>ng)&&ng>0);
 vector<array<int,8>> G(ng);
 set<array<int,8>> ps;
 for(auto& p:G){
  for(int& a:p)req(bool(cin>>a)&&a>=0&&a<8);
  auto sortp=p;sort(sortp.begin(),sortp.end());
  for(int i=0;i<8;i++)req(sortp[i]==i);
  req(ps.insert(p).second);
 }
 auto im=[](const array<int,8>&p,int x){int y=0;for(int j=0;j<8;j++)if((x>>j)&1)y|=1<<p[j];return y;};
 array<int,256> at;at.fill(-1);
 int nr=0;
 for(int x=0;x<256;x++)if(d(x,0)>=4&&d(x,0)%2==0&&all_of(W.begin(),W.end(),[&](int y){return d(x,y)>=4;}))at[x]=nr++;
 req(nr<=128);
 vector<int> requested;
 for(int j=2;j<argc;j++)requested.push_back(stoi(argv[j]));
 sort(requested.begin(),requested.end(),greater<int>());
 set<I> seen;uint64_t oriented=0;
 ifstream f(argv[1]); req(bool(f));
 string line;
 while(getline(f,line)){
  istringstream r(line);vector<int>S;int x;
  while(r>>x){req(x>=0&&x<256);S.push_back(x);}
  req(r.eof()&&S.size()==13&&is_sorted(S.begin(),S.end())&&adjacent_find(S.begin(),S.end())==S.end());
  req(includes(S.begin(),S.end(),W.begin(),W.end())&&pressure(S)==8);
  vector<int> out;
  set_difference(S.begin(),S.end(),W.begin(),W.end(),back_inserter(out));
  req(pressure(out)==goal);
  I z=0;for(int a:out){req(at[a]>=0);z|=I(1)<<at[a];}
  req(seen.insert(z).second);
  int stab=0;
  for(auto &p:G){
   vector<int>w1;for(int a:W)w1.push_back(im(p,a));sort(w1.begin(),w1.end());req(w1==W);
   I t=0;
   for(int a:out){int j=at[im(p,a)];req(j>=0);t|=I(1)<<j;}
   req(z<=t);
   stab+=t==z;
  }
  req(stab&&ng%stab==0);oriented+=ng/stab;
  if(!requested.empty()){
    vector<int> p;set<int>A(out.begin(),out.end());
    while(!A.empty()){
      vector<int> c={*A.begin()};A.erase(A.begin());
      for(size_t i=0;i<c.size();i++)
       for(auto q=A.begin();q!=A.end();)if(d(c[i],*q)==2){c.push_back(*q);q=A.erase(q);}else ++q;
      if(c.size()>1)p.push_back(pressure(c));
    }
    sort(p.begin(),p.end(),greater<int>());req(p==requested);
  }
 }
 cout<<argv[1]<<" "<<seen.size()<<" "<<oriented<<"\n";
}
