#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int even(int x){return x|((__builtin_popcount(x)&1)<<3);}
int odd(int x){return x|((1^(__builtin_popcount(x)&1))<<3);}
vector<int> entries(U x){vector<int> s;for(int i=0;i<64;i++)if((x>>i)&1)s.push_back(i);return s;}
int permute(int x,const array<int,4>&pi){int y=0;for(int j=0;j<4;j++)if((x>>j)&1)y|=1<<pi[j];return y&7;}
U image(U x,const array<int,4>&pi){U y=0;for(int j:entries(x))y|=1ULL<<(permute(even(j/8),pi)*8+permute(odd(j%8),pi));return y;}
bool valid(U x){
 for(int i=0;i<4;i++)for(int j=0;j<i;j++){
  int d=((1<<i)^(1<<j))&7;bool a=1,b=1;
  for(int z:entries(x)){a&=(x>>(z^d))&1;b&=(x>>(z^(d*8)))&1;if(!a&&!b)break;}
  if(a&&b)return false;
 }return true;
}
U fork(const vector<int>&s,const vector<int>&t){
 U f=0;
 for(int a:s)for(int b:t){
  int p=(a%8)^(b%8),v=(a/8)^(b/8)^(b%8);
  f|=1ULL<<(8*p+v);f|=1ULL<<(8*p+(v^p));
  if(f==~U(0))return f;
 }return f;
}
U costs(U a,U b){
 U z=0;
 for(int i=0;i<7;i++){int x=(a>>(5*i))&31,y=(b>>(5*i))&31;int u=x/5+y/5,v=x%5+y%5;
  z|=U(5*min({4,u,v+1})+min({4,u+1,v}))<<(5*i);}
 return z;
}
using Triple=array<U,3>;
Triple tr(U a,U b,U c){return{min(a,b),max(a,b),c};}
int main(){
 map<U,set<U>> orbits;
 map<U,vector<int>> words;
 ifstream li("labelled.txt");U x,y,z;
 while(li>>hex>>x>>y){orbits[y].insert(x);words[x]=entries(x);}
 array<int,4> p{0,1,2,3};vector<array<int,4>> P;do P.push_back(p);while(next_permutation(p.begin(),p.end()));
 for(auto const&[r,S]:orbits){set<U>T;for(auto const&q:P)T.insert(image(r,q));if(T!=S||!S.count(r))return 1;for(U f:S)if(!valid(f))return 2;}
 set<Triple> recipes,done;
 ifstream rr("recipes.txt");while(rr>>hex>>x>>y>>z)for(auto const&q:P)recipes.insert(tr(image(x,q),image(y,q),image(z,q)));
 uint64_t attempted=0,passed=0;
 for(auto l=orbits.begin();l!=orbits.end();++l)for(auto r=l;r!=orbits.end();++r)for(U b:r->second){
  U a=l->first,c=fork(words.at(a),words.at(b));++attempted;
  if(c==~U(0)||!valid(c))continue;
  if(!words.count(c)||!recipes.count(tr(a,b,c)))return 3;
  for(auto const&q:P)done.insert(tr(image(a,q),image(b,q),image(c,q)));
  ++passed;
 }
 if(done!=recipes)return 4;
 map<U,map<U,pair<int,bool>>> states;
 ifstream cc("caps.txt");int n;
 while(cc>>hex>>x>>y>>dec>>n)if(!states[x].emplace(y,pair{n,false}).second)return 5;
 for(int j=0;j<4;j++){
  U x=1ULL<<((1<<j)&7),y=0;
  for(int i=1;i<=7;i++)y|=U((i>>j&1)?5:1)<<(5*(i-1));
  auto&q=states.at(x).at(y);if(q.first!=1)return 6;q.second=true;
 }
 uint64_t tested=0;
 for(auto [a,b,c]:done)for(auto const&[x,m]:states.at(a))for(auto const&[y,n]:states.at(b)){
  auto&z=states.at(c).at(costs(x,y));++tested;
  int k=m.first+n.first+1;
  if(z.first>k)return 7;if(z.first==k)z.second=true;
 }
 int maxc=0,count=0;
 for(auto const&[f,M]:states)for(auto const&[x,r]:M){
  if(!r.second)return 8;maxc=max(maxc,r.first);++count;
 }
 if(states.size()!=words.size())return 9;
 cout<<"independent colour joins "<<attempted<<" accepted "<<passed<<" literal recipes "<<done.size()<<'\n';
 cout<<"independent all-cap combinations "<<tested<<" certified exact minima "<<count<<" maximum "<<maxc<<'\n';
}
