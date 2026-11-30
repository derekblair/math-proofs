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
using B=array<uint64_t,104>;
using V=array<int,13>;
constexpr uint64_t Den=3ull<<20;
vector<V> events;
int tags,words;
struct Group{int a,b,k,x,link,pend,y,link2,pen2;};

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
// Separate exhaustive colour constraints, without reusing the primary composition.
vector<vector<int>> extendedOptions(Group g,int parent){
 if(g.y<0)return options(g,parent);
 vector<vector<int>> result;
 for(int stem=1;stem<=3;stem++)for(int leaf=1;leaf<=3;leaf++){
  bool possible=false;
  for(int inside=1;inside<=3;inside++)if(inside!=parent)
   possible|=((inside!=stem)==bool(g.link2)&&((inside^parent)!=leaf)==bool(g.pen2));
  if(possible)for(auto row:options(g,stem)){row.push_back(leaf);result.push_back(row);}
 }
 sort(result.begin(),result.end());result.erase(unique(result.begin(),result.end()),result.end());return result;
}
uint32_t present(uint32_t w){return (w|(w>>1))&0x55555555;}
bool compatible(uint32_t a,uint32_t b){return !(present(a)&present(b)&present(a^b));}
bool sub(uint32_t a,uint32_t b){return !(present(a)&~present(b))&&!(present(a)&present(a^b));}
struct Candidate{B mask;uint32_t q;bool operator==(Candidate const&)const=default;};
struct Hash{
 size_t operator()(Candidate const&x)const{
  uint64_t z=x.q;for(int i=0;i<words;i++)z=(z^x.mask[i])*0x9e3779b97f4a7c15ull;return z^(z>>37);
 }
};
struct Cover{
 B full;
 vector<Candidate> hits[6656];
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
  for(int s=0;s<words;s++)for(auto w=full[s]^X[s];w;w&=w-1){
   int pos=64*s+countr_zero(w),m=0;
   for(auto &a:hits[pos])if(compatible(a.q,q)&&++m==nb)break;
   if(!m)return;
   if(m<nb)nb=m,best=pos;
  }
  for(auto&a:hits[best])if(compatible(a.q,q)){
   B Y{};for(int s=0;s<words;s++)Y[s]=X[s]|a.mask[s];run(Y,q|a.q);
  }
 }
};
vector<uint32_t> compute(vector<Group> const&G,vector<int>const&h){
 vector<int>tag;
 for(auto&g:G){tag.push_back(g.a);tag.push_back(g.b);if(g.x>=0)tag.push_back(g.x);if(g.y>=0)tag.push_back(g.y);}
 vector<vector<int>> A{{}};
 for(int k=0;k<G.size();k++){
  vector<vector<int>> B;
  for(auto a:A)for(auto&b:extendedOptions(G[k],h[k])){auto u=a;u.insert(u.end(),b.begin(),b.end());B.push_back(u);}
  A=move(B);
 }
 assert(A.size()<=6656);
 words=(A.size()+63)/64;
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
  for(int s=0;s<words;s++)for(auto w=x[s];w;w&=w-1)C.hits[s*64+countr_zero(w)].push_back({x,y});
 for(int i=0;i<A.size();i++){auto&r=C.hits[i];sort(r.begin(),r.end(),[](auto&a,auto&b){return popcount(present(a.q))<popcount(present(b.q));});}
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

int main(int argc,char**argv){
 assert(argc==4);
 tags=getenv("ANCHOR")?11:9;
 bool more=getenv("LONG");
 vector<pair<int,int>> E;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(a||b!=1)E.push_back({a,b});
 assert(E.size()==9);
 for(int i=1;i<256;i++){
  int v[6]={};for(int j=1;j<5;j++)v[j]=(i>>(2*j-2))&3;
  V r{};int k=0;for(auto[a,b]:E)r[k++]=(array<int,4>{0,2,1,3})[v[a]^v[b]];
  events.push_back(r);
 }
 if(getenv("ANCHOR"))for(int c=1;c<=3;c++){V X{};X[9]=X[10]=c;events.push_back(X);}
 ifstream in(argv[1]);int ng=atoi(argv[3]);vector<Group> G(ng);
 int accepted=0,total=0;uint64_t worst=0;
 vector<pair<vector<int>,int>> opts;vector<int> h;
 auto go=[&](auto const&self,int k)->void{
  if(h.size()==ng){opts.push_back({h,k==1?3:6});return;}
  for(int c=1;c<=min(3,k+1);c++){h.push_back(c);self(self,max(k,c));h.pop_back();}
 };
 go(go,0);
 while(1){
  bool ok=true;
  for(auto&g:G){
   g.y=-1;g.link2=g.pen2=0;
   if(!(in>>g.a>>g.b>>g.k>>g.x>>g.link>>g.pend)){ok=false;break;}
   if(more&&!(in>>g.y>>g.link2>>g.pen2)){ok=false;break;}
  }
  if(!ok)break;
  uint64_t w=UINT64_MAX;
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
   uint64_t bound=0;
   for(auto m:terms){
    bool shadow=false;
    for(auto n:terms)if(n!=m&&sub(n,m)){shadow=true;break;}
    if(!shadow)bound+=weigh(m);
   }
   w=min(w,bound);
  }

  if(getenv("ALL_SCORES")) cout<<"SCORE "<<w<<endl;
  worst=max(worst,w);++total;accepted+=(w<Den);
  if(w>=Den){cout<<"HARD ";for(auto g:G){
   cout<<g.a<<" "<<g.b<<" "<<g.k<<" "<<g.x<<" "<<g.link<<" "<<g.pend<<" ";
   if(more)cout<<g.y<<" "<<g.link2<<" "<<g.pen2<<" ";
   }cout<<w<<endl;}
 }
 cout<<"passed "<<accepted<<"/"<<total<<" max "<<worst<<" den "<<Den<<endl;
}
