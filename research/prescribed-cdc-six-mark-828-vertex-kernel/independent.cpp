#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using E = uint16_t;
using W = vector<uint8_t>;
constexpr int F = 4096;
array<int,3*F> seen{};
int tick=0;
vector<E> flip_dp(W const& seq) {
 // The mark load is a packed state; the palette transition links layer states.
 vector<E> p{0},q;
 for (auto letter:seq) {
  ++tick; q.clear();
  for (auto z:p) for(int c=0;c!=3;++c) {
   int old=z/F;
   if(c==old) continue;
   int next=c*F+((z%F)^(((old+1)^(c+1))<<(2*letter)));
   if(seen[next]!=tick) {seen[next]=tick; q.push_back(next);}
  }
  p.swap(q);
 }
 sort(begin(p),end(p));return p;
}
struct Candidate { int size; vector<E> profile; };
array<unordered_map<string,vector<Candidate>>,7> bucket;
void store(W const& w,int k,int cap) {
 vector<E> dp=flip_dp(w);
 string s;for (auto c:w) s+=char(c+1);
 for (int mask=0;mask<(1<<w.size());++mask)
  if (__builtin_popcount((unsigned)mask)<=cap) {
   string signature;
   for(int j=0;j<(int)s.size();++j) if(mask&(1<<j)) signature+=s[j];
   bucket[k][signature].push_back(Candidate{(int)w.size(),dp});
  }
}
void candidate_rec(W& w,int k,int d,int cap) {
 if(!d) {store(w,k,cap);return;}
 for(int j=0;j<k;++j){w.push_back(j);candidate_rec(w,k,d-1,cap);w.pop_back();}
}
unordered_map<string,bool> memo;
unordered_map<string, vector<E>> tables;
bool compress(W const& w,W const& sites,int i) {
 W norm;string name,anch;
 array<int,6> perm;perm.fill(-1);
 unsigned next=0;
 for(unsigned j=i;j<w.size();++j){
  auto c=w[j];if(perm[c]<0)perm[c]=next++;
  norm.push_back(perm[c]);name+=char(perm[c]+1);
 }
 for(auto p:sites) if(p>=i) anch+=name[p-i];
 string key=name+char(0)+anch;
 if(auto it=memo.find(key);it!=memo.end())return it->second;
 auto& all=bucket[next];
 auto x=all.find(anch);
 if(x==all.end())return memo[key]=false;
 auto [it, fresh]=tables.try_emplace(name);
 if(fresh)it->second=flip_dp(norm);
 auto const& old=it->second;
 for(auto const& cand:x->second){
  if(cand.size>=(int)norm.size())break;
  if(includes(old.begin(),old.end(),cand.profile.begin(),cand.profile.end())) return memo[key]=true;
 }
 return memo[key]=false;
}
struct Row {W word, anchors;int k;};
int main(int argc,char**argv) {
 assert(argc==3);
 const int D=stoi(argv[1]),H=stoi(argv[2]);assert(D<=6&&H<=3);
 for(int k=1;k<=6;++k)for(int d=0;d<=D;++d){W w;candidate_rec(w,k,d,H);}
 vector<Row> layer{Row{{},{},0}};
 for (unsigned n=0;!layer.empty();++n) {
  assert(n<21);
  vector<size_t> ct(H+1);vector<Row> next;
  for(auto const&r:layer) {
   ++ct[r.anchors.size()];
   for(int a=0;a<min(r.k+1,6);++a) {
    W w=r.word;w.push_back(a);
    for(int p=0;p<=1;++p) {
     if((int)r.anchors.size()+p>H) continue;
     W s=r.anchors;if(p)s.push_back(n);
     bool bad=false;
     // Lengths one and zero are included as candidates, but no one-letter
     // block is compressible: an empty word has the same boundary hue.
     for(int i=0;i+1<(int)w.size()&&!bad;++i) bad=compress(w,s,i);
     if(!bad)next.push_back(Row{w,s,max(r.k,a+1)});
    }
   }
  }
  cout<<n;for(auto x:ct)cout<<' '<<x;cout<<endl;
  layer.swap(next);
 }
}
