#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=__uint128_t;
using V=array<int8_t,16>;
using Key=array<int8_t,4>;
struct Row{V a; U w;};
using Buckets=map<Key,vector<Row>>;
U choose(int n,int k){
 U c=1;for(int j=1;j<=k;j++)c=c*(n-j+1)/j;
 return c;
}
string dec(U x){string z; do{z+=char(48+x%10);x/=10;}while(x);reverse(z.begin(),z.end());return z;}
int sgn(int x,int y){return popcount(unsigned(x&y))%2?-1:1;}
bool test(int w,int b){return -b<=w&&w<=b&&((w%4+4)%4)==1;}
Buckets supports(int d,int cap,int k,const V &bounds){
 int n=1<<d;
 V v{};
 Buckets out;
 U counted=0;
 auto rec=[&](auto self,int x,int left,U w)->void{
  if(x==n){
   assert(!left);
   counted+=w;
   V t=v;
   for(int g=1;g<n;g*=2)for(int y=0;y<n;y++)if(!(y&g)){
    auto a=t[y],b=t[y|g];t[y]=a+b;t[y|g]=a-b;
   }
   for(int y=1;y<n;y++)if(abs(t[y])>bounds[y]&&popcount(unsigned(y))==1)return;
   Key key{};
   for(int i=0;i<d;i++)key[i]=t[1<<i];
   out[key].push_back({t,w});return;
  }
  for(int j=max(0,left-(n-1-x)*cap);j<=min(cap,left);j++){
   v[x]=j;self(self,x+1,left-j,w*choose(cap,j));
  }
 };
 rec(rec,0,k,1);assert(counted==choose(n*cap,k));return out;
}
bool leaf(const vector<const V*> &vs,const V &b,int d,int q){
 for(int y=1;y<(1<<d);y++){
  if(popcount(unsigned(y))==1)continue;
  for(int h=0;h<q;h++){
   int w=0;for(int x=0;x<q;x++)w+=sgn(h,x)*(*vs[x])[y];
   if(!test(w,b[y]))return false;
  }
 }
 return true;
}
int main(int argc,char**){
 bool extend=argc==2;
 int r,j;
 while(cin>>r>>j){
  assert(r==5||r==6);
  array<int,8>S{};
  for(auto &x:S)cin>>x;
  set<int>uniq(S.begin(),S.end());assert(uniq.size()==8);
  vector<int> D;
  for(int y=1;y<(1<<r);y++){
   int c=0;for(int x:S)c+=sgn(x,y)<0;
   if(min(c,8-c)==1)D.push_back(y);
  }
  auto cutbound=[&](int y){
   int c=0;for(int x:S)c+=sgn(x,y)<0;
   return 1+2*min(c,8-c);
  };
  if(extend){
   while(D.size()<3){
    vector<int> P{0};
    for(int y:D){int len=P.size();for(int i=0;i<len;i++)P.push_back(P[i]^y);}
    int best=-1,score=1<<30;
    for(int y=1;y<(1<<r);y++)if(find(P.begin(),P.end(),y)==P.end()){
     int c=0;for(int x:P)c+=cutbound(x^y)*cutbound(x^y);
     if(c<score){score=c;best=y;}
    }
    assert(best>0);D.push_back(best);
   }
  }
  int d=D.size(),n=1<<d,q=1<<(7-r),cap=1<<(r-d);
  assert(d<=4);
  set<int>span;
  V b{};
  for(int y=0;y<n;y++){
   int t=0;for(int i=0;i<d;i++)if(y>>i&1)t^=D[i];
   assert(span.insert(t).second);
   int c=0;for(int x:S)c+=sgn(x,t)<0;
   b[y]=1+2*min(c,8-c);
  }
  auto odd=supports(d,cap,16/q+1,b),even=supports(d,cap,16/q,b);
  array<vector<array<int,4>>,4> menus;
  for(int i=0;i<d;i++){
   array<int,4> row{};
   auto rec=[&](auto self,int x)->void{
    if(x==q){
     for(int h=0;h<q;h++){
      int w=0;for(int j=0;j<q;j++)w+=sgn(h,j)*row[j];
      if(!test(w,b[1<<i]))return;
     }
     menus[i].push_back(row);return;
    }
    int lim=min<int>(16/q+(x==0),b[1<<i]);
    if((lim%2)!=(x==0))--lim;
    for(int v=-lim;v<=lim;v+=2){row[x]=v;self(self,x+1);}
   };
   rec(rec,0);
  }
  array<Key,4> keys{};
  U simple=0,kept=0,pairs=0;
  vector<const vector<Row>*> bank(q);
  vector<const V*> v(q);
  auto matches=[&](auto self,int i,U w)->void{
   if(i==q){
    ++pairs;
    if(leaf(v,b,d,q))kept+=w;
    return;
   }
   for(const auto &row:*bank[i]){
    v[i]=&row.a;self(self,i+1,w*row.w);
   }
  };
  auto keysRec=[&](auto self,int i)->void{
   if(i==d){
    U w=1;
    for(int x=0;x<q;x++){
     const auto &bucket=x?even:odd;
     auto it=bucket.find(keys[x]);if(it==bucket.end())return;
     bank[x]=&it->second;
     U sum=0;for(auto &z:it->second)sum+=z.w;
     w*=sum;
    }
    simple+=w;matches(matches,0,1);return;
   }
   for(auto &row:menus[i]){
    for(int x=0;x<q;x++)keys[x][i]=row[x];
    self(self,i+1);
   }
  };
  keysRec(keysRec,0);
  U all=choose(1<<r,16/q+1);for(int x=1;x<q;x++)all*=choose(1<<r,16/q);
  assert(kept%cap==0&&all%(1<<r)==0&&kept<=simple);
  cout<<r<<' '<<j<<' '<<d<<' '<<dec(simple/cap)<<' '<<dec(kept/cap)
      <<' '<<dec(all/(1<<r))<<' '<<dec(pairs)<<endl;
 }
}
