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
struct Edge{int to; bool anchor;};
int main(int argc,char**argv){
 assert(argc==4);
 int D=stoi(argv[1]),H=stoi(argv[2]), B=stoi(argv[3]); assert(D<=6&&H>=1&&H<=3&&B<=100);
 for(int m=1;m<=6;++m){string s;for(int d=0;d<=D;++d)candidates(m,d,s);}
 vector<Row> states;
 vector<vector<Edge>> edges;
 unordered_map<string,int> ids;
 auto add=[&](Row r){
  string key=r.w+"|"+to_string(r.p);
  auto [it,fresh]=ids.try_emplace(key,states.size());
  if(fresh){states.push_back(r);edges.emplace_back();}
  return it->second;
 };
 add({"",0});
 for(unsigned i=0;i<states.size();++i){
  Row r=states[i]; int n=r.w.size(); assert(n<21);
  char last=r.w.empty()?'0':min(char('5'),char(*max_element(r.w.begin(),r.w.end())+1));
  for(char c='0';c<=last;++c) for(int b=0;b<2;++b) {
   Row w{r.w+c,r.p|((Pos)b<<n)};
   if(__builtin_popcount(w.p)>H){
    int k=__builtin_ctz(w.p)+1;
    w.w.erase(0,k); w.p>>=k; char names[6]={}, j='0';
    for(char& a:w.w){ if(!names[a-'0']) names[a-'0']=j++;a=names[a-'0'];}
   }
   bool ok=true;
   for(int k=int(w.w.size())-2;k>=0;--k) if(compress(w.w,w.p,k)){ok=false;break;}
   if(ok){int j=add(w);edges[i].push_back({j,(bool)b}); }
  }
 }
 vector<int> order(states.size());
 int n=0,ne=0; for(auto& i:order)i=n++;
 for(auto&e:edges)ne+=e.size();
 sort(order.begin(),order.end(),[&](int a,int b){return states[a].w.size()<states[b].w.size();});
 cout<<"graph "<<n<<" "<<ne<<endl;
 vector<int> p(n,-10000),q(n);p[0]=0;
 for(int k=0;k<=B;++k){
  fill(q.begin(),q.end(),-10000);
  for(int i:order)if(p[i]>=0)for(auto [j,b]:edges[i]){
   if(!b){assert(states[i].w.size()+1==states[j].w.size());p[j]=max(p[j],p[i]+1);}
   else q[j]=max(q[j],p[i]+1);
  }
  cout<<k<<" "<<*max_element(p.begin(),p.end())<<endl;
  p.swap(q);
 }
}
