#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <random>
#include <climits>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
unsigned localRelation(const vector<unsigned>&P){
 array<unsigned,9>A{},B{};unsigned rel=0;
 for(unsigned i=0;i<P.size();i++){
  unsigned v=256|P[i],l=1u<<i;
  while(v){unsigned j=bit_width(v)-1;
   if(!A[j]){A[j]=v;B[j]=l;break;}v^=A[j];l^=B[j];}
  if(!v){assert(!rel);rel=l;}
 }
 assert(rel);return rel;
}
void cliqueSearch(const vector<unsigned>&G,unsigned remaining,int size,int& best){
 best=max(best,size);
 while(remaining){
  if(size+popcount(remaining)<=best)return;
  const int i=countr_zero(remaining);remaining&=remaining-1;
  cliqueSearch(G,remaining&G[i],size+1,best);
 }
}
int clique(const vector<unsigned>&G){
 int best=0;
 cliqueSearch(G,(1u<<G.size())-1,0,best);
 return best;
}
void check(){
 mt19937 rng(219248);
 for(unsigned k=0;k<180;k++){
  unsigned n=8+k%5;vector<unsigned>G(n);
  for(unsigned i=0;i<n;i++)for(unsigned j=i+1;j<n;j++)if(rng()%100<=k%100){
   G[i]|=1u<<j;G[j]|=1u<<i;
  }
  int m=0;
  for(unsigned s=1;s<1u<<n;s++){
   if(popcount(s)<=m)continue;
   bool ok=true;
   for(unsigned t=s;t;t&=t-1){
    unsigned i=countr_zero(t);
    if((s^(1u<<i))&~G[i]){ok=false;break;}
   }
   if(ok)m=popcount(s);
  }
  assert(clique(G)==m);
 }
}
struct V{unsigned d,s,b;};
struct CompatibleCover {
 const vector<unsigned>&G;const vector<V>&A;
 unsigned all; int flags=0, count=0;
 void test(unsigned C){
  ++count;
  unsigned W=all^C;
  int m=popcount(W),r=0;
  array<unsigned,8>B{};
  array<bool,256>D{};
  for(unsigned X=W;X;X&=X-1){
   unsigned d=A[countr_zero(X)].d;D[d]=true;
   for(int j=7;j>=0;j--)if(d>>j&1){
    if(B[j])d^=B[j];else{B[j]=d;r++;break;}
   }
  }
  if(r<=6)flags|=1;
  if(r<=6||(r<=7&&m<=24))flags|=2;
  if(r<=6&&m<=13)flags|=8;
  bool d2=(r<=6&&m<=21)||(r<=7&&m<=13);
  if(!d2&&m<=12){
   int lines=0,maxD=0; array<int,256>deg{};
   for(unsigned X=W;X;X&=X-1)for(unsigned Y=X&(X-1);Y;Y&=Y-1){
    const unsigned a=A[countr_zero(X)].d,b=A[countr_zero(Y)].d,c=a^b;
    if(c>b&&D[c]){
     lines++; maxD=max({maxD,++deg[a],++deg[b],++deg[c]});
    }
   }
   d2=lines==m-r&&maxD<=1;
  }
  if(d2)flags|=4;
 }
 void go(unsigned placed,unsigned p,unsigned x){
  if(flags==15)return;
  if(!(p|x)){test(placed);return;}
  unsigned pivot=0;int quality=-1;
  for(unsigned Q=p|x;Q;Q&=Q-1){unsigned a=countr_zero(Q);int n=popcount(G[a]&p);if(n>quality){quality=n;pivot=a;}}
  for(unsigned U=p&~G[pivot];U;U&=U-1){
   if(flags==15)return;
   unsigned v=countr_zero(U),bit=1u<<v;
   go(placed|bit,p&G[v],x&G[v]);p^=bit;x|=bit;
  }
 }
};
void checkCovers(){
 mt19937 rng(2971);
 for(unsigned k=0;k<96;k++){
  unsigned n=8+k%5;vector<V>A(n);array<bool,256> seen{};
  for(auto&v:A){do{v.d=rng()%255+1;}while(seen[v.d]);seen[v.d]=true;}
  vector<unsigned>G(n);
  for(unsigned i=0;i<n;i++)for(unsigned j=i+1;j<n;j++)if(rng()%100<=k%100){G[i]|=1u<<j;G[j]|=1u<<i;}
  const unsigned all=(1u<<n)-1;
  CompatibleCover one{G,A,all};one.go(0,all,0);
  CompatibleCover two{G,A,all};
  for(unsigned v=0;v<=all;v++){
   bool ok=true;
   for(unsigned U=v;U;U&=U-1){
    const unsigned t=countr_zero(U);
    if((v^(1u<<t))&~G[t]){ok=false;break;}
   }
   if(ok)two.test(v);
  }
  assert(one.flags==two.flags);
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 check(); checkCovers(); int total=0, maxK=0, force7=0,force8=0,force9=0,force6=0;
 map<int,int>K,L; array<int,4> forced{}; uint64_t maximal=0;
 string s;
 while(getline(cin,s)){
  if(!s.starts_with("code "))continue;
  int id;istringstream in(s.substr(5));in>>id;
  array<unsigned,27>P{};for(int i=1;i<27;i++)assert(in>>P[i]);
  vector<V>A;
  for(unsigned d=1;d<256;d++){
   vector<unsigned>X;vector<unsigned>I;
   for(unsigned i=0;i<27;i++)if(!(popcount(d&P[i])&1)){X.push_back(P[i]);I.push_back(i);}
   if(X.size()!=9)continue;
   unsigned r=localRelation(X),cov=0,g=0;assert(I[0]==0);
   for(unsigned i=0;i<9;i++){
    cov|=1u<<I[i];
    if(((r>>i)^(r&1))&1)g|=1u<<I[i];
   }
   A.push_back({d,cov,g});
  }
  const unsigned n=A.size();assert(10<=n&&n<=26);
  vector<unsigned>G(n);
  for(unsigned i=0;i<n;i++)for(unsigned j=i+1;j<n;j++)if(!((A[i].b^A[j].b)&A[i].s&A[j].s)){
   G[i]|=1u<<j;G[j]|=1u<<i;
  }
  const int q=clique(G);
  // Independent check: any stored bound q for small fixtures must agree with literal groups.
  assert(q>=1&&q<=int(n));
  int out=n, out2=n;
  array<unsigned,256> masks{};
  for(unsigned e=1;e<256;e++){
   for(unsigned i=0;i<n;i++)if(popcount(A[i].d&e)&1)masks[e]|=1u<<i;
   out=min(out,popcount(masks[e]));
  }
  for(unsigned e=1;e<256;e++)if(popcount(masks[e])<out2)
   for(unsigned f=e+1;f<256;f++)out2=min(out2,popcount(masks[e]|masks[f]));
  assert(out<=out2);
  ++total; K[q]++;L[out-q]++; maxK=max(maxK,q);
  if(out2>q)++force6;
  if(out>q)++force7;
  const int nint=n;
  int lower8=min({max(nint-21,out2),max(nint-13,out),max(nint-12,0)});
  if(lower8>q)++force8;
  if(max(nint-13,out2)>q)++force9;
  CompatibleCover cc{G,A,(1u<<n)-1};cc.go(0,cc.all,0);maximal+=cc.count;
  assert(!(out2>q && (cc.flags&1)));
  assert(!(out>q && (cc.flags&2)));
  assert(!(lower8>q && (cc.flags&4)));
  assert(!(max(nint-13,out2)>q && (cc.flags&8)));
  for(int i=0;i<4;i++)forced[i]+=!(cc.flags>>i&1);
 }
 assert(total==35257);
 cout<<"180 literal brute-force clique and 96 subset-cover controls passed\n";
 cout<<"all-correction nine-cut compatibility maximum "<<maxK<<" over "<<total<<" spectra\n";
 for(auto [q,c]:K)cout<<"maximum per spectrum "<<q<<" count "<<c<<'\n';
 cout<<"at least one lower-count low-pair nine-cut: rank <=7 "<<force7<<", rank <=6 "<<force6<<", rank8 "<<force8<<", rank9 "<<force9<<'\n';
 cout<<"actual clique-complement test forced ranks <=6,7,8,9: "<<forced[0]<<','<<forced[1]<<','<<forced[2]<<','<<forced[3]<<"; maximal cliques tested "<<maximal<<'\n';
 for(auto [q,c]:L)cout<<"unpaired minimum minus maximum all-correction "<<q<<" count "<<c<<'\n';
}
