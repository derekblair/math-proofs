#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Key = array<bitset<4096>,3>;
using Pos = uint32_t;
struct Row {string w; Pos p;};
struct Cand {string w; vector<int> q;};
vector<Cand> cats[7];
unordered_map<string,Key> old;
unordered_map<string,bool> memo;
void walks(string const& w, int i, unsigned hue, unsigned z, vector<int>& dst) {
 if(i==(int)w.size()) { dst.push_back((hue-1)*4096+z);return;}
 for(unsigned d=1;d<=3;++d) if(d!=hue) walks(w,i+1,d,z^((d^hue)<<(2*(w[i]-'0'))),dst);
}
void candidates(int m, int rem, string &s) {
 if(!rem) { vector<int> v;walks(s,0,1,0,v);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());cats[m].push_back({s,v});return;}
 for(int j=0;j<m;++j){s+='0'+j;candidates(m,rem-1,s);s.pop_back();}
}
bool sub(string const&w,string const&p) {
 int n=0; for(auto c:w) if(n<(int)p.size()&&p[n]==c)++n;
 return n==(int)p.size();
}
bool compress(string const& w,Pos mask,int i) {
 string s,p;char names[6]={};int m=0;
 for(int j=i;j<(int)w.size();++j) {
  int k=w[j]-'0';
  if(!names[k]) names[k]='0'+(m++);
  s+=names[k];if((mask>>j)&1) p+=names[k];
 }
 string k=s+"|"+p;
 if(auto it=memo.find(k);it!=memo.end())return it->second;
 auto [it,fresh]=old.try_emplace(s);
 if(fresh){
  vector<int> out;walks(s,0,1,0,out);for(auto x:out)it->second[x/4096].set(x%4096);
 }
 for(auto const& c:cats[m]){
  if(c.w.size()>=s.size())break;
  if(c.w.size()<p.size()||!sub(c.w,p))continue;
  bool ok=true;
  for(auto x:c.q) if(!it->second[x/4096].test(x%4096)){ok=false;break;}
  if(ok) return memo[k]=true;
 }
 return memo[k]=false;
}
int main(int argc,char**argv) {
 assert(argc>=3);
 int D=stoi(argv[1]),H=stoi(argv[2]);assert(0<=H&&H<=3&&0<=D&&D<=6);
 for(int m=1;m<=6;++m){string s;for(int d=0;d<=D;++d)candidates(m,d,s);}
 vector<Row> cur={{"",0}};
 for(int n=0;!cur.empty();++n) {
  assert(n<21);
  vector<size_t> counts(H+1,0);vector<Row> next;
  for(auto const& r:cur){
   int k=__builtin_popcount(r.p);
   ++counts[k];
   char last=r.w.empty()?'0':min(char('5'),char(*max_element(r.w.begin(),r.w.end())+1));
   for(char c='0';c<=last;++c){
    string v=r.w+c;
    for(int p=0;p<=1;++p){
     if(k+p>H)continue;
     Pos b=r.p|((Pos)p<<n);bool ok=true;
     for(int i=n-1;i>=0;--i)if(compress(v,b,i)){ok=false;break;}
     if(ok)next.push_back({v,b});
    }
   }
  }
  cout<<n;for(auto x:counts)cout<<" "<<x;cout<<endl;
  cur.swap(next);
 }
}
