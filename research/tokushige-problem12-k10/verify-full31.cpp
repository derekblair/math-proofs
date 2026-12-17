#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using P=std::array<int,9>;
std::set<std::vector<int>> good;
std::map<P,unsigned> rows;
P p{};
std::uint64_t total=0,ordinary=0,coalesced=0;
int M(int x){return (x%3+3)%3;}
P canon(P const& p){
  P best=p;
  for(int a=0;a<3;++a)for(int b=0;b<3;++b)for(int sign:{1,-1}){
    P q{};
    for(int r=0;r<3;++r)for(int s=0;s<3;++s)
      q[r*3+s]=p[3*M(sign*r+a)+M(sign*s+b)];
    best=std::min(best,q);
  }
  return best;
}
std::vector<int> shape(P const &p){
  std::vector<int> s;
  for(auto x:p)if(x)s.push_back(x);
  std::sort(s.begin(),s.end());return s;
}
void check(std::string const&line, bool splitBlocks=false){
    const auto tab=line.find('\t');
    assert(tab!=std::string::npos);
    std::istringstream ns(line.substr(0,tab));P p{};
    std::string word;
    for(int &j:p){assert(bool(getline(ns,word,',')));j=std::stoi(word);assert(j>=0);}
    assert(!getline(ns,word,','));
    assert(std::accumulate(p.begin(),p.end(),0)==31);
    assert(canon(p)==p&&!good.count(shape(p)));
    assert(rows.emplace(p,0).second);
    std::vector<int> formed;
    std::istringstream gs(line.substr(tab+1));std::string g;
    P seen{},totalLow{},totalHigh{};
    while(getline(gs,g,'|')){
      const unsigned split=g.find(':');
      assert(split>0&&split+2==g.size());
      const int phase=g.back()-'0';assert(0<=phase&&phase<3);
      std::vector<int> coordinates;

      if(splitBlocks){
        std::istringstream ss(g.substr(0,split));std::string item;
        while(getline(ss,item,',')){
          assert(item.size()>=3&&item[1]=='.');
          int t=item[0]-'0';int cnt=std::stoi(item.substr(2));
          assert(0<=t&&t<9&&cnt>0&&seen[t]+cnt<=p[t]);seen[t]+=cnt;
          for(int i=0;i<cnt;i++)coordinates.push_back(t);
        }
      }else{
        for(unsigned i=0;i<split;++i){
          int t=g[i]-'0';assert(0<=t&&t<9&&p[t]>0&&!seen[t]);seen[t]=p[t];
          for(int j=0;j<p[t];++j)coordinates.push_back(t);
        }
      }
      const int n=coordinates.size();
      assert(n>0);
      bool pure=std::all_of(coordinates.begin(),coordinates.end(),[&](int a){return a==coordinates[0];});
      assert(pure||n<=12);
      formed.push_back(n);
      std::vector<int> w;
      for(int d=0;d<3;++d)for(int i=0;i<n/3+(M(d-phase)<n%3);++i)w.push_back(d);
      P low{},high{};low.fill(31);
      if(pure){
        for(int j=0;j<n;++j){
           int t=coordinates[j],d=w[j];
           ++high[d];++high[3+M(d-t/3)];++high[6+M(d-t%3)];
        }
        low=high;
      }else{
        do{
            P h{};
            for(int j=0;j<n;++j){
              int t=coordinates[j],d=w[j];
              ++h[d];++h[3+M(d-t/3)];++h[6+M(d-t%3)];
            }
            for(unsigned j=0;j<9;++j){low[j]=std::min(low[j],h[j]);high[j]=std::max(high[j],h[j]);}
        }while(std::next_permutation(w.begin(),w.end()));
      }
      for(unsigned j=0;j<9;++j){totalLow[j]+=low[j];totalHigh[j]+=high[j];}
    }
    for(int j=0;j<9;++j)assert(seen[j]==p[j]);
    std::sort(formed.begin(),formed.end());assert(good.count(formed));
    for(int j=0;j<9;++j)assert(totalLow[j]>=10-j/3&&totalHigh[j]<=11+j/3);
}
void scan(int i,int n){
    if(i<8){for(int j=n;j>=0;--j){p[i]=j;scan(i+1,n-j);}return;}
    p[i]=n;++total;
    if(good.count(shape(p))){++ordinary;return;}
    auto it=rows.find(canon(p));assert(it!=rows.end());++it->second;++coalesced;
}
int main(){
    std::ifstream sizes("K10-GOOD-SHAPES.tsv");
    std::string l;
    while(std::getline(sizes,l)){
      std::istringstream s(l.substr(0,l.find('\t')));std::string w;std::vector<int> a;
      while(getline(s,w,','))a.push_back(std::stoi(w));
      assert(good.insert(a).second);
    }
    assert(good.size()==2184);
    std::ifstream input("K10-FULL-PREFIX-CERT.tsv");
    while(std::getline(input,l))check(l);
    assert(rows.size()==1108776);
    std::ifstream split("K10-SPLIT-PREFIX.tsv");
    unsigned listed=0;while(std::getline(split,l)){check(l,true);++listed;}
    assert(listed==390);
    assert(rows.size()==1109166);
    scan(0,31);
    assert(total==61523748&&ordinary==41573862&&coalesced==19949886);
    for(auto const &[p,n]:rows)assert(n>=1);
    std::cout<<"raw "<<total<<" ordinary "<<ordinary<<" merged "<<coalesced<<" certificate rows "<<rows.size()<<" missing 0\n";
}
