#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using B=array<uint64_t,16>;
using V=array<int,13>;
constexpr uint64_t Den=3ull<<20;
vector<V> events;
int tags;
struct Group{int a,b,k,x,link,pend;};

vector<vector<int>> options(Group g,int c){
 vector<vector<int>> R;
 for(int s=1;s<=3;s++)for(int r=1;r<=3;r++){
  if(g.x<0&&(s!=c||r!=0+1))continue;
  if(g.x>=0){
   bool ok=false;
   for(int u=1;u<=3;u++)if(u!=c)
    if((u!=s)==bool(g.link)&&((u^c)!=r)==bool(g.pend))ok=true;
   if(!ok)continue;
  }
  for(int a=1;a<=3;a++)if(a!=s){
   int b=s^a;
   auto add=[&](int u,int v){if(g.x<0)R.push_back({u,v});else R.push_back({u,v,r});};
   if(!g.k)add(a,b);
   else {add(s,b);add(b,b);}
  }
 }
 sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());return R;
}
uint32_t present(uint32_t w){return (w|(w>>1))&0x55555555;}
bool compatible(uint32_t a,uint32_t b){return !(present(a)&present(b)&present(a^b));}
bool sub(uint32_t a,uint32_t b){return !(present(a)&~present(b))&&!(present(a)&present(a^b));}
struct Candidate{B mask;uint32_t q;bool operator==(Candidate const&)const=default;};
struct Hash{
 size_t operator()(Candidate const&x)const{
  uint64_t z=x.q;for(auto w:x.mask)z=(z^w)*0x9e3779b97f4a7c15ull;return z^(z>>37);
 }
};
struct Cover{
 B full;
 vector<Candidate> hits[1024];
 vector<uint32_t> minimal;
 unordered_set<Candidate,Hash> seen;
 uint64_t nodes=0;
 void run(B X,uint32_t q){
  ++nodes;
  for(auto a:minimal)if(sub(a,q))return;
  if(X==full){
   erase_if(minimal,[&](auto a){return sub(q,a);});
   minimal.push_back(q);return;
  }
  if(!seen.insert({X,q}).second)return;
  int best=-1,nb=INT32_MAX;
  for(int s=0;s<16;s++)for(auto w=full[s]^X[s];w;w&=w-1){
   int pos=64*s+countr_zero(w),m=0;
   for(auto &a:hits[pos])if(compatible(a.q,q)&&++m==nb)break;
   if(!m)return;
   if(m<nb)nb=m,best=pos;
  }
  for(auto&a:hits[best])if(compatible(a.q,q)){
   B Y{};for(int s=0;s<16;s++)Y[s]=X[s]|a.mask[s];run(Y,q|a.q);
  }
 }
};
vector<uint32_t> compute(vector<Group> const&G,vector<int>const&h){
 vector<int>tag;
 for(auto&g:G){tag.push_back(g.a);tag.push_back(g.b);if(g.x>=0)tag.push_back(g.x);}
 vector<vector<int>> A{{}};
 for(int k=0;k<G.size();k++){
  vector<vector<int>> B;
  for(auto a:A)for(auto&b:options(G[k],h[k])){auto u=a;u.insert(u.end(),b.begin(),b.end());B.push_back(u);}
  A=move(B);
 }
 assert(A.size()<=1024);
 Cover C;C.full.fill(0);
 for(int i=0;i<A.size();i++)C.full[i>>6]|=1ull<<(i&63);
 set<pair<B,uint32_t>> D;
 for(auto&r:events){
  uint32_t p=0;int j=0;
  for(int i=0;i<tags;i++)if(find(tag.begin(),tag.end(),i)==tag.end())p|=r[i]<<(2*j++);
  B w{};
  for(int i=0;i<A.size();i++){
   bool ok=true;
   for(int j=0;j<tag.size();j++)if(r[tag[j]]&&r[tag[j]]!=A[i][j])ok=false;
   if(ok)w[i>>6]|=1ull<<(i&63);
  }
  if(w!=B{})D.insert({w,p});
 }
 for(auto [x,y]:D)
  for(int s=0;s<16;s++)for(auto w=x[s];w;w&=w-1)C.hits[s*64+countr_zero(w)].push_back({x,y});
 for(auto&r:C.hits)sort(r.begin(),r.end(),[](auto&a,auto&b){return popcount(present(a.q))<popcount(present(b.q));});
 C.run(B{},0);
 return C.minimal;
}
uint32_t palette(uint32_t m,array<int,4> val){
 uint32_t z=0;
 for(int j=0;j<tags;j++)z|=val[(m>>(2*j))&3]<<(2*j);
 return z;
}
uint64_t weigh(uint32_t m){
 int n=0,p=0,hue=0;
 for(int j=0;j<tags;j++)if(int x=(m>>(2*j))&3){n++;p^=x;hue|=1<<x;}
 if(!n)return Den;if(n==1)return Den/3;
 return (Den/3)>>(n-2+(p!=0||((n>=3||(n>=2&&getenv("PAIR_HALF")))&&popcount(unsigned(hue))==1)));
}

bool fallback(set<uint32_t> const&terms, set<string> const&cert,int width){
 uint32_t mask=0;
 for(auto x:terms)mask|=present(x);
 int n=popcount(mask);
 if(!n)return terms.empty();
 vector<uint32_t> targets;
 if(n<=width)targets.push_back(mask);
 else for(uint32_t K=mask;K;K=(K-1)&mask)if(popcount(K)==width)targets.push_back(K);
 for(uint32_t K:targets){
  vector<uint32_t> proj;
  int m=popcount(K),p=1;
  for(auto w:terms){
   uint32_t r=0;int j=0;
   for(auto b=K;b;b&=b-1,j++)r|=((w>>countr_zero(b))&3)<<(2*j);
   proj.push_back(r);
  }
  for(int j=0;j<m;j++)p*=3;
  string key(p,'0');
  for(int j=0;j<p;j++){
   int z=j;uint32_t feat=0;
   for(int k=0;k<m;k++)feat|=(1+z%3)<<(2*k),z/=3;
   if(none_of(proj.begin(),proj.end(),[&](auto term){return sub(term,feat);}))key[j]='1';
  }
  if(cert.count(key))return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==4);
 tags=10;
 set<string> cert;
 if(getenv("SUPPORT_CERT")){ifstream cf(getenv("SUPPORT_CERT"));int m;string key;while(cf>>m>>key)cert.insert(key);}
 vector<pair<int,int>> E;
 int shape=atoi(argv[2]);
 assert(shape==11||shape==13||shape==14);
 vector<pair<int,int>> bad;
 if(shape==11)bad={{0,1},{0,2},{1,2},{3,4},{3,5}};
 else if(shape==13)bad={{0,1},{0,2},{1,3},{2,4},{3,4}};
 else bad={{0,1},{0,2},{1,3},{2,4},{3,5}};
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)
  if(find(bad.begin(),bad.end(),pair{a,b})==bad.end())E.push_back({a,b});
 assert(E.size()==10);
 for(int i=1;i<1024;i++){
  int v[6]={};for(int j=1;j<6;j++)v[j]=(i>>(2*j-2))&3;
  V r{};int k=0;for(auto[a,b]:E)r[k++]=(array<int,4>{0,2,1,3})[v[a]^v[b]];
  events.push_back(r);
 }
 ifstream in(argv[1]);int ng=atoi(argv[3]);vector<Group> G(ng);
 int accepted=0,total=0,geometry=0;uint64_t worst=0;
 vector<pair<vector<int>,int>> opts;vector<int> h;
 auto go=[&](auto const&self,int k)->void{
  if(h.size()==ng){opts.push_back({h,k==1?3:6});return;}
  for(int c=1;c<=min(3,k+1);c++){h.push_back(c);self(self,max(k,c));h.pop_back();}
 };
 go(go,0);
 while(1){
  bool ok=true;
  for(auto&g:G)if(!(in>>g.a>>g.b>>g.k>>g.x>>g.link>>g.pend)){ok=false;break;}
  if(!ok)break;
  uint64_t w=UINT64_MAX;
  bool byG=false;vector<set<uint32_t>> fall;
  vector<pair<vector<int>,vector<uint32_t>>> R;
  for(auto&[h,t]:opts)R.emplace_back(h,compute(G,h));
  for(int keep=0;keep<(1<<ng);keep++){
   set<uint32_t> terms;
   for(auto&[h,M]:R){
    array<int,4> val{0,1,2,3};
    do {
     for(auto m:M){
      for(int j=0;j<ng;j++)if(keep>>j&1)m|=h[j]<<(2*(tags-ng+j));
      terms.insert(palette(m,val));
     }
    }while(next_permutation(val.begin()+1,val.end()));
   }
   uint64_t bound=0;set<uint32_t> survived;
   for(auto m:terms){
    bool shadow=false;
    for(auto n:terms)if(n!=m&&sub(n,m)){shadow=true;break;}
    if(!shadow){bound+=weigh(m);survived.insert(m);}
   }
   w=min(w,bound);
   if(!cert.empty()&&bound>=Den)fall.push_back(survived);
  }

  if(w>=Den)for(auto&t:fall)if(fallback(t,cert,6)||fallback(t,cert,7)){byG=true;break;}
  geometry+=byG;
  if(getenv("ALL_SCORES")) cout<<"SCORE "<<w<<endl;
  worst=max(worst,w);++total;accepted+=(w<Den||byG);
  if(w>=Den&&!byG){cout<<"HARD ";for(auto g:G)cout<<g.a<<" "<<g.b<<" "<<g.k<<" "<<g.x<<" "<<g.link<<" "<<g.pend<<" ";cout<<w<<endl;}
 }
 cout<<"passed "<<accepted<<"/"<<total<<" max "<<worst<<" den "<<Den<<" geometry "<<geometry<<endl;
}
