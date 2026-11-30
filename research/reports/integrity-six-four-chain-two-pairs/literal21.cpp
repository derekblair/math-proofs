#include <algorithm>
#include <cassert>
#include <cstdint>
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
string digits(I x){
 if(!x)return "0";
 string s;
 while(x){s+=char('0'+x%10);x/=10;}
 reverse(s.begin(),s.end());return s;
}
struct Count{
 P p;
 unordered_map<W,I> memo;
 I go(W S){
  if(!S)return 1;
  if(auto x=memo.find(S);x!=memo.end())return x->second;
  I z=0;
  for(W M=S;M;){
   int x=pop(M);
   if(!(p[x]&S))z+=go(S^bit(x));
  }
  return memo.emplace(S,z).first->second;
 }
 I run(const P& Q,int a=-1,int b=-1){
  p=Q;if(a>=0)p[b]|=bit(a);
  memo.clear();return go(bit(p.size())-1);
 }
};
int main(int argc,char**argv){
 Count t;
 uint64_t rows=0,chains=0,wins=0,pr=0;
 for(string line;getline(cin,line);){
  istringstream is(line);int a,b,q;if(!(is>>a>>b>>q))return 4;
  P p;for(W x;is>>x;)p.push_back(x);
  int n=p.size();assert(n>=8&&n<=22);
  ++rows;
  I Z=t.run(p);assert(Z>0);
  bool found=false,chain=true;
  for(int i=0;i<n&&!found;i++)for(int j=i+1;j<n;j++){
    if((p[i]&bit(j))||(p[j]&bit(i)))continue;
    chain=false;
    ++pr;
    I X=t.run(p,i,j);
    if(3*X>=Z&&3*X<=2*Z){
     if(argc>1)cout<<a<<" "<<b<<" "<<q<<" "<<n<<" "<<i<<" "<<j<<" "<<digits(Z)<<" "<<digits(X)<<"\n";
     ++wins;found=true;break;
    }
  }
  if(chain){
   assert(Z==1);++chains;
   if(argc>1)cout<<a<<" "<<b<<" "<<q<<" "<<n<<" -1 -1 1 0\n";
  }
  if(!found&&!chain){cerr<<"unresolved "<<line<<"\n";return 3;}
 }
 cerr<<"rows "<<rows<<" balance "<<wins<<" chains "<<chains<<" comparisons "<<pr<<"\n";
}
