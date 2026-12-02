#include <algorithm>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using W=uint64_t;
using I=__uint128_t;
using P=vector<W>;
W bit(int i){return W(1)<<i;}
int pop(W& w){int i=__builtin_ctzll(w);w&=w-1;return i;}
string digits(const mpz_class& x){return x.get_str();}
string digits(I x){
 if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}
 reverse(s.begin(),s.end());return s;
}
template<class Z> struct Count{
 struct Cell { W key; uint32_t generation=0; Z count; };
 P p;
 vector<Cell> table=vector<Cell>(512);
 uint32_t generation=1;
 size_t used=0;
 size_t hash(W key) const {
   key ^= key>>17; key *= 0xbf58476d1ce4e5b9ULL;
   key ^= key>>24; key *= 0x94d049bb133111ebULL;
   key ^= key>>27;
   return key & (table.size()-1);
 }
 size_t locate(W key) const {
   size_t i=hash(key);
   while(table[i].generation==generation && table[i].key!=key)
     i=(i+1)&(table.size()-1);
   return i;
 }
 void grow(){
   auto old=move(table);
   table=vector<Cell>(2*old.size());
   for(auto &e:old)if(e.generation==generation)table[locate(e.key)]=move(e);
 }
 Z go(W S){
  if(!S)return Z(1);
  size_t i=locate(S);
  if(table[i].generation==generation)return table[i].count;
  Z z=0;
  for(W M=S;M;){
   int x=pop(M);
   if(!(p[x]&S))z+=go(S^bit(x));
  }
  if(2*(used+1)>=table.size())grow();
  table[locate(S)]={S,generation,z};++used;return z;
 }
 Z run(const P& Q,int a=-1,int b=-1){
  p=Q;if(a>=0)p[b]|=bit(a);
  if(++generation==0){for(auto& e:table)e.generation=0; generation=1;}
  used=0;return go(bit(p.size())-1);
 }
};
template<class Z> struct Fused{
 Count<Z> totals, events;
 int a=0,b=0;
 Z stop(W S){
  if(!(S&bit(a)))return totals.go(S); // a removed first, rest unrestricted
  if(!(S&bit(b)))return Z(0);        // b removed first
  size_t i=events.locate(S);
  if(events.table[i].generation==events.generation)return events.table[i].count;
  Z z=0;
  for(W M=S;M;){
   int x=pop(M);
   if(!(totals.p[x]&S))z+=stop(S^bit(x));
  }
  if(2*(events.used+1)>=events.table.size())events.grow();
  events.table[events.locate(S)]={S,events.generation,z};++events.used;
  return z;
 }
 Z run(const P& P0,int a0=-1,int b0=-1){
  if(a0<0)return totals.run(P0);
  assert(P0==totals.p&&a0!=b0);
  a=a0;b=b0;
  if(++events.generation==0){for(auto &e:events.table)e.generation=0;events.generation=1;}
  events.used=0;
  return stop(bit(P0.size())-1);
 }
};
uint64_t rows=0,chains=0,wins=0,queries=0;
template<class Z> bool check(Fused<Z>& t,int a,int b,int q,const P& p,bool output){
 int n=p.size();assert(n>=10&&n<=34);
 ++rows;
 const Z total=t.run(p);assert(total>0);
 bool chain=true;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  if((p[i]&bit(j))||(p[j]&bit(i)))continue;
  chain=false;++queries;
  const Z x=t.run(p,i,j);
  if(3*x>=total&&3*x<=2*total){
   if(output)cout<<a<<" "<<b<<" "<<q<<" "<<n<<" "<<i<<" "<<j<<" "<<digits(total)<<" "<<digits(x)<<"\n";
   ++wins;return true;
  }
 }
 if(chain){
  assert(total==1);++chains;
  if(output)cout<<a<<" "<<b<<" "<<q<<" "<<n<<" -1 -1 1 0\n";
 }
 return chain;
}
int main(int argc,char**argv){
 Fused<I> fast;Fused<mpz_class> big;
 for(string line;getline(cin,line);){
  istringstream is(line);int a,b,q;if(!(is>>a>>b>>q))return 4;
  P p;for(W x;is>>x;)p.push_back(x);
  bool ok=p.size()<=33?check(fast,a,b,q,p,argc>1):check(big,a,b,q,p,argc>1);
  if(!ok){cerr<<"unresolved "<<line<<"\n";return 3;}
 }
 cerr<<"rows "<<rows<<" balance "<<wins<<" chains "<<chains<<" comparisons "<<queries<<"\n";
}
