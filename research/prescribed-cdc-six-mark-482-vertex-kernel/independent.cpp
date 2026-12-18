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
int main(int argc,char**argv){
 assert(argc==4);
 const int D=stoi(argv[1]),H=stoi(argv[2]),B=stoi(argv[3]);assert(D<=6&&H>=1&&H<=3&&B<=100);
 for(int k=1;k<=6;++k)for(int d=0;d<=D;++d){W w;candidate_rec(w,k,d,H);}
 vector<Row> states;vector<vector<int>> plain,pin;
 map<pair<W,W>,int> index;
 auto add=[&](Row r){
  auto [it,fresh]=index.emplace(make_pair(r.word,r.anchors),states.size());
  if(fresh){states.push_back(r);plain.emplace_back();pin.emplace_back();}
  return it->second;
 };
 add({{},{},0});
 int m=0, L=0;
 for(size_t i=0;i<states.size();i++){
  auto r=states[i];int n=r.word.size();L=max(L,n);assert(n<21);
  for(int p=0;p<2;p++) for(int x=0;x<min(r.k+1,6);x++){
   W a=r.anchors,w=r.word;w.push_back(x);if(p)a.push_back(n);
   int offset=0;if((int)a.size()>H){offset=a.front()+1;a.erase(a.begin());}
   bool ok=true;
   for(int k=offset;k+1<(int)w.size()&&ok;k++)if(compress(w,a,k))ok=false;
   if(!ok)continue;
   array<int,6> dict;dict.fill(-1);int t=0;W z;
   for(auto j=w.begin()+offset;j!=w.end();j++){if(dict[*j]<0)dict[*j]=t++;z.push_back(dict[*j]);}
   for(auto& j:a)j-=offset;
   int j=add({z,a,t});
   (p?pin[i]:plain[i]).push_back(j);++m;
  }
 }
 cout<<"graph "<<states.size()<<' '<<m<<endl;
 vector<int> a(states.size(),-10000),b;a[0]=0;
 for(int p=0;p<=B;p++){
  // Independent repeated length propagation, rather than sorting states.
  for(int l=0;l<L;l++) {
   b=a;
   for(size_t i=0;i<states.size();i++)if(a[i]>=0)
     for(int j:plain[i]){assert(states[j].word.size()==states[i].word.size()+1);b[j]=max(b[j],a[i]+1);}
   a.swap(b);
  }
  cout<<p<<' '<<*max_element(a.begin(),a.end())<<endl;
  b.assign(states.size(),-10000);
  for(size_t i=0;i<states.size();i++)if(a[i]>=0)
    for(int j:pin[i])b[j]=max(b[j],a[i]+1);
  a.swap(b);
 }
}
