#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <chrono>
using namespace std;
using U=uint64_t;
using Pair=pair<int,int>;
const int neg=-1000000000;
int pc(U x){ return popcount(x); }
int lsb(U x){ return countr_zero(x); }
struct Atlas {
 int n; U all; vector<Pair> e; vector<U> in,out;
 vector<int> D,sums; vector<U> banned;
 Atlas(int n):n(n),all((1ULL<<n)-1),in(n),out(n),banned(n){
  for(int j=0;j<n;j++)for(int i=0;i<j;i++){if(j>i+1)e.emplace_back(i,j);out[i]|=1ULL<<j;in[j]|=1ULL<<i;}
 }
 void flip(int k){ auto [i,j]=e[k];in[i]^=1ULL<<j;in[j]^=1ULL<<i;out[i]^=1ULL<<j;out[j]^=1ULL<<i; }
 int id(int d){ return n*(n-1)/2-d; }
 void mark(U s) {U comp=all^s;for(U x=s;x;x&=x-1)banned[lsb(x)]|=comp;}
 void dense(int d) {
  assert(n<=20);D.resize(all+1);sums.resize(all+1);fill(banned.begin(),banned.end(),0);
  for(U s=1;s<=all;s++){
   U x=s;int b=neg;
   for(;x;x&=x-1){int i=lsb(x);U r=s^(1ULL<<i);b=max(b,D[r]+pc(in[i]&r));}
   D[s]=b;sums[s]=sums[s&(s-1)]+pc(out[lsb(s)]);
  }
  assert(D[all]==id(d));
  for(U s=0;s<=all;s++){int k=pc(s);if(D[s]+D[all^s]+sums[s]-k*(k-1)/2>=id(d)-1)mark(s);}
 }
 template<typename F>void states(int k,int cap,F emit) {
  auto go=[&](auto&& self,int r,int hi,int left,U s)->void{
   emit(s|((1ULL<<r)-1));
   if(!r)return;
   for(int x=1;x<=min(hi,left);x++)self(self,r-1,x,left-x,s|(1ULL<<(r-1+x)));
  };
  go(go,k,n-k,cap,0);
 }
 struct Node{int f=neg,g=neg;};
 void narrow(int d) {
  fill(banned.begin(),banned.end(),0);
  vector<unordered_map<U,Node>> layer(n+1);
  const int cap=2*d+1;
  for(int k=0;k<=n;k++)states(k,cap,[&](U s){assert(layer[k].try_emplace(s).second);});
  layer[0].at(0).f=0;layer[n].at(all).g=0;
  for(int k=0;k<n;k++)for(auto &[s,v]:layer[k])if(v.f>neg)
   for(U x=all^s;x;x&=x-1){int i=lsb(x);auto it=layer[k+1].find(s|(1ULL<<i));if(it!=layer[k+1].end())it->second.f=max(it->second.f,v.f+pc(in[i]&s));}
  assert(layer[n].at(all).f==id(d));
  for(int k=n-1;k>=0;k--)for(auto &[s,v]:layer[k]){
   for(U x=all^s;x;x&=x-1){int i=lsb(x);auto it=layer[k+1].find(s|(1ULL<<i));if(it!=layer[k+1].end()&&it->second.g>neg)v.g=max(v.g,it->second.g+pc(in[i]&s));}
   if(v.f>neg&&v.g>neg&&v.f+v.g>=id(d)-1)mark(s);
  }
 }
 vector<U> changes(int start,int d,bool reduced,bool audit) {
  if(reduced)narrow(d);else dense(d);
  if(audit){assert(n<=20);auto b=banned;if(reduced)dense(d);else narrow(d);assert(b==banned);}
  vector<U> v(n);
  for(int i=start;i<(int)e.size();i++){auto [a,b]=e[i];if(!((banned[b]>>a)&1))v[b]|=1ULL<<a;}
  return v;
 }
 void verify_words(int k,const vector<U> &allWords){
  // Literal permutations, independent of either DP.
  vector<U> inv; vector<int> p(n);
  for(int i=0;i<n;i++)p[i]=i;
  do {U pat=0;vector<int> idx(n);
   for(int j=0;j<n;j++)idx[p[j]]=j;
   // Count all inversions, not just eligible coordinates.
   int cnt=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)cnt+=idx[i]>idx[j];
   for(int i=0;i<(int)e.size();i++){auto [a,b]=e[i];if(idx[a]>idx[b])pat|=1ULL<<i;}
   // Pack inversion count in upper bits.
   inv.push_back(pat|((U)cnt<<48));
  }while(next_permutation(p.begin(),p.end()));
  vector<U> ok;
  for(U s=0;s<(1ULL<<e.size());s++){
   if(pc(s)>k)continue;
   bool yes=true;
   for(U p:inv)if((int)(p>>48)<2*pc((p&((1ULL<<48)-1))&s)){yes=false;break;}
   if(yes)ok.push_back(s);
  }
  assert(ok==allWords);
 }
 void run(int k,bool reduced,bool audit,bool literal,bool fingerprints,bool dump){
  vector<U> hist(k+1), words, totals(k+1);
  U count=0,total=0,hash=0;
  auto visit=[&](auto&& self,int start,int d,U w)->void{
   hist[d]++;totals[d]+=w;++count;total+=w;
   U q=w+0x9e3779b97f4a7c15ULL; q=(q^(q>>30))*0xbf58476d1ce4e5b9ULL;q=(q^(q>>27))*0x94d049bb133111ebULL;hash^=q^(q>>31);
   if(literal||fingerprints||dump)words.push_back(w);
   if(d==k)return;
   const auto child=changes(start,d,reduced,audit);
   for(int b=2;b<n;b++)for(U x=child[b];x;x&=x-1){
    int i=(b-1)*(b-2)/2+lsb(x);
    flip(i);self(self,i+1,d+1,w|(i<64?(1ULL<<i):0));flip(i);
   }
  };
  visit(visit,0,0,0);
  if(literal||fingerprints||dump)sort(words.begin(),words.end());
  if(dump){for(U w:words)cout<<w<<'\n';return;}
  if(literal)verify_words(k,words);
  uint32_t old=0x811c9dc5;
  for(U w:words)old=(old^(uint32_t)w)*16777619U;
  cout<<"h="<<n<<" b="<<k<<" count="<<count;
  if(e.size()<=64)cout<<" sum="<<total<<" xor64="<<hash<<" rolling32="<<old;
  cout<<" hist=";
  for(U h:hist)cout<<h<<',';
  cout<<endl;
 }
};
int main(int argc,char**argv){
 int n=argc>1?stoi(argv[1]):7;
 assert(n>=2&&n<64);
 Atlas a(n);int k=argc>2?stoi(argv[2]):a.e.size();assert(k>=0);
 string mode=argc>3?argv[3]:"dense";
 a.run(k,mode=="narrow"||mode=="audit",mode=="audit",argc>4&&string(argv[4])=="literal",argc>4&&string(argv[4])=="fingerprint",argc>4&&string(argv[4])=="dump");
}
