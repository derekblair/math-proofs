#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <vector>
using namespace std;
using P = pair<int,int>;
using A = vector<P>;
bool dominates(P a,P b){return a.first>=b.first&&a.second>=b.second;}
A trim(A a){
 A frontier;
 for(P p:a){
  if(any_of(frontier.begin(),frontier.end(),[&](P q){return dominates(q,p);}))continue;
  erase_if(frontier,[&](P q){return dominates(p,q);});
  frontier.push_back(p);
  assert(frontier.size()<=2);
 }
 sort(frontier.begin(),frontier.end());
 return frontier;
}

class Tables{
 int n,sz; vector<P> val; vector<A> book;map<A,int> lookup;
 vector<vector<int>> product,compatible; vector<uint16_t> lut;
 P fork(P x,P y)const{
  auto [a,b]=x;auto [c,d]=y;
  return {min({n,a+c,1+b+d}),min({n,b+d,1+a+c})};
 }
 int key(int a,int b,int c,int d)const{return ((a*sz+b)*sz+c)*sz+d;}
 bool directPass(P u,int x,int y)const{
  for(P v:book[y])for(P w:book[x]){
   auto [a,b]=fork(u,v);
   if(a+w.first>=n&&b+w.second>=n)return true;
  }
  return false;
 }
public:
 explicit Tables(int B):n(B){
  for(int a=0;a<=n;a++)for(int b=0;b<=n;b++)if(abs(a-b)<=1)val.emplace_back(a,b);
  book.push_back({});
  for(P p:val)book.push_back({p});
  for(int i=0;i<n;i++)book.push_back({{i,i+1},{i+1,i}});
  sz=book.size();assert(sz==4*n+2);
  for(int i=0;i<sz;i++)lookup.emplace(book[i],i);
  product.assign(sz,vector<int>(sz));compatible=product;
  for(int i=0;i<sz;i++)for(int j=0;j<sz;j++){
   A f;for(P p:book[i])for(P q:book[j]){
    f.push_back(fork(p,q));compatible[i][j]|=p.first+q.first>=n&&p.second+q.second>=n;
   }
   product[i][j]=lookup.at(trim(move(f)));
  }
  lut.resize(size_t(sz+1)*sz*sz*sz);
  for(int x=0;x<=sz;x++)for(int y=0;y<sz;y++)for(int p=0;p<sz;p++)for(int q=0;q<sz;q++)
   lut[key(x,y,p,q)]=loop(x,y,p,q);
 }
 int loop(int x,int y,int p,int q)const{
  A a;
  for(int z=0;z<int(val.size());z++)
   if((x==sz||compatible[product[z+1][p]][x])&&compatible[product[z+1][q]][y])
    a.emplace_back(n-val[z].first,n-val[z].second);
  return lookup.at(trim(move(a)));
 }
 int direct(int x,int y,int p,int q)const{
  A a;
  for(auto [u,v]:val)if((x==sz||directPass({u,v},x,p))&&directPass({u,v},y,q))
   a.emplace_back(n-u,n-v);
  return lookup.at(trim(move(a)));
 }
 int query(int x,int y,int p,int q)const{return lut[key(x,y,p,q)];}
 int size()const{return sz;}
 uint64_t audit()const{
  uint64_t k=0;
  for(int x=0;x<=sz;x++)for(int y=0;y<sz;y++)for(int p=0;p<sz;p++)for(int q=0;q<sz;q++){
   if(query(x,y,p,q)!=direct(x,y,p,q))abort();
   ++k;
  }
  return k;
 }
};
int main(int argc,char**argv){
 if(argc>2)return 2;int B=argc==2?atoi(argv[1]):4;
 if(B<1||B>8)return 3;
 Tables t(B);
 cout<<"all exact paired-cut lookup entries "<<t.audit()<<" at clipped threshold "<<B<<", cap codes "<<t.size()<<endl;
 vector<array<int,4>> r(1<<18);mt19937 rng(21646);
 for(auto&x:r){x[0]=rng()%(t.size()+1);for(int j=1;j<4;j++)x[j]=rng()%t.size();}
 uint64_t a0=0;
 for(bool fast:{false,true}){
  uint64_t z=0;auto start=chrono::steady_clock::now();
  for(auto [a,b,c,d]:r)z=z*29+(fast?t.query(a,b,c,d):t.loop(a,b,c,d));
  if(fast&&z!=a0)return 4;a0=z;
  cout<<"mode "<<fast<<" microseconds "<<chrono::duration_cast<chrono::microseconds>(chrono::steady_clock::now()-start).count()<<" checksum "<<z<<endl;
 }
}
