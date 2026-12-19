#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
struct Graph {
  int n; vector<pair<int,int>> e;
  void path(int a,int b,int k) {
    for(int i=1;i<k;++i){ e.push_back({a,n}); a=n++; }
    e.push_back({a,b});
  }
};
bool sat(const Graph &g,unsigned bits){
  uint32_t R[24]={};
  for(int i=0;i<2*g.n;++i) R[i]|=1u<<i;
  for(unsigned i=0;i<g.e.size();++i) {
    auto [u,v]=g.e[i]; int c=(bits>>i)&1;
    R[2*u+c]|=1u<<(2*v+(c^1)); R[2*v+c]|=1u<<(2*u+(c^1));
  }
  for(int j=0;j<2*g.n;++j) for(int i=0;i<2*g.n;++i) if(R[i]>>j&1) R[i]|=R[j];
  for(int i=0;i<g.n;++i) if((R[2*i]>>(2*i+1)&1) && (R[2*i+1]>>(2*i)&1)) return false;
  return true;
}
bool alt(unsigned bits,int off,int len){
  for(int i=1;i<len;++i) if((bits>>(off+i-1)&1)==(bits>>(off+i)&1))return false;
  return true;
}
int main(){
  map<string,int> kinds; uint64_t checked=0;
  for(int p=1;p<=13;++p) for(int q=p;q<=13;++q) for(int r=q;r<=13;++r){
    if(p+q<4 || p+q+r>13)continue;
    Graph g{2,{}};g.path(0,1,p);g.path(0,1,q);g.path(0,1,r);
    for(unsigned s=0;s<1u<<g.e.size();++s){++checked;assert(sat(g,s));}
    ++kinds["theta"];
  }
  for(int p=4;p<=12;++p)for(int q=p;q<=12;++q)if(p+q<=13){
    Graph g{1,{}};g.path(0,0,p);g.path(0,0,q);int count=0;
    for(unsigned s=0;s<1u<<g.e.size();++s){
      ++checked; bool no=(p%2 && q%2 && alt(s,0,p)&&alt(s,p,q) && (s&1)!=(s>>p&1));
      assert(sat(g,s)!=no);count+=no;
    }
    if(count) cout<<"figure8 "<<p<<" "<<q<<" "<<count<<"\n";
    ++kinds["figure8"];
  }
  for(int p=4;p<=12;++p)for(int q=p;q<=12;++q)for(int k=1;p+q+k<=13;++k){
    Graph g{2,{}};g.path(0,0,p);g.path(1,1,q);g.path(0,1,k);int count=0;
    for(unsigned s=0;s<1u<<g.e.size();++s){
      ++checked;
      bool no=p%2&&q%2&&alt(s,0,p)&&alt(s,p,q)&&alt(s,p+q,k)
        && ((s&1)!=(s>>(p+q)&1)) && ((s>>p&1)!=(s>>(p+q+k-1)&1));
      assert(sat(g,s)!=no);count+=no;
    }
    if(count)cout<<"barbell "<<p<<" "<<q<<" "<<k<<" "<<count<<"\n";
    ++kinds["barbell"];
  }
  for(int p=4;p<=12;++p){
    Graph g{1,{}};g.path(0,0,p);
    for(unsigned s=0;s<1u<<g.e.size();++s){++checked;assert(sat(g,s));}
    ++kinds["cycle"];
  }
  for(auto [k,n]:kinds)cout<<k<<" kernels "<<n<<"\n";
  cout<<"total label masks "<<checked<<"\n";
}
