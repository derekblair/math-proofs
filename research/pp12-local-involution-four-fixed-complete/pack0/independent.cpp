#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using W=uint64_t;using Z=__uint128_t;
constexpr Z all=((Z)1<<66)-1;
struct Hash { size_t operator()(Z z) const { return hash<W>{}((W)z)^(hash<W>{}((W)(z>>64))*0x9e3779b97f4a7c15ull); } };
int low(Z z){return (W)z?__builtin_ctzll((W)z):64+__builtin_ctzll((W)(z>>64));}
vector<Z> masks;
vector<vector<int>> G;
W code(vector<int> q){
 sort(q.begin(),q.end());W x=0;assert(q.size()==4);
 for(int v:q){assert(0<=v&&v<768);x=(x<<10)+(v+1);}return x;
}
unordered_set<W> nonfree;
W fixedTotal;
struct Fixed{
 vector<pair<Z,vector<int>>> C;
 vector<int> by[66],order,sel;
 Fixed(const vector<int>&p,Z target){
  vector<bool> seen(p.size());
  for(int i=0;i<(int)p.size();++i)if(!seen[i]){
    Z f=0;bool ok=true;vector<int> c;
    for(int j=i;!seen[j];j=p[j]){
      seen[j]=true;if(f&masks[j])ok=false;f|=masks[j];c.push_back(j);
    }
    if(!ok)continue;
    int k=C.size();C.push_back({f,c});for(Z x=f;x;x&=x-1)by[low(x)].push_back(k);
  }
  for(Z x=target;x;x&=x-1)order.push_back(low(x));
  sort(order.begin(),order.end(),[&](int a,int b){return by[a].size()<by[b].size();});
 }
 void run(Z left){
   if(!left){assert(++fixedTotal<=300000);nonfree.insert(code(sel));return;}
   int k=-1;for(int x:order)if(left>>x&1){k=x;break;}
   assert(k>=0);
   for(int j:by[k]){
      auto &[m,c]=C[j];if((left&m)!=m)continue;
      size_t size=sel.size();sel.insert(sel.end(),c.begin(),c.end());
      run(left^m);sel.resize(size);
   }
 }
};
int main(){
 W full=0,freeFull=0,repSum=0;
 for(int i=0;i<6;++i){
  int lab,orbit,stab,n,nreps;W h,l;
  cin>>lab>>orbit>>stab>>n>>nreps>>h>>l;
  assert(cin&&lab==i&&orbit*stab==4608&&n==768);
  Z target=all^(((Z)h<<64)|l);
  masks.resize(n);
  vector<Z> by[4];
  for(auto &m:masks){
    int q;cin>>q>>h>>l;m=((Z)h<<64)|l;
    assert(cin&&0<=q&&q<4&&(m&target)==m);
    by[q].push_back(m);
  }
  unordered_map<Z,W,Hash> left;
  for(Z a:by[0])for(Z c:by[2])if(!(a&c))++left[a|c];
  W raw=0;
  for(Z b:by[1])for(Z d:by[3])if(!(b&d)){
     auto pos=left.find(target^(b|d));if(pos!=left.end())raw+=pos->second;
  }
  G.assign(stab,vector<int>(n));fixedTotal=0;nonfree.clear();
  int unit=0;
  for(auto&p:G){
    bool id=true;for(int j=0;j<n;++j){cin>>p[j];id&=j==p[j];}
    if(id){++unit;continue;}Fixed(p,target).run(target);
  }
  assert(unit==1&&(raw+fixedTotal)%stab==0);
  W free=raw-nonfree.size();
  unordered_set<W> O;
  for(int i=0;i<nreps;++i){
    vector<int> S(4);Z r=0;
    for(int&j:S){cin>>j;assert(cin&&0<=j&&j<n&&!(r&masks[j]));r|=masks[j];}
    assert(r==target);
    W cur=code(S),best=~(W)0;assert(!nonfree.count(cur));
    int fix=0;
    for(const auto&p:G){
      auto u=S;for(int&j:u)j=p[j];
      W k=code(u);best=min(best,k);fix+=k==cur;
    }
    assert(fix==1&&O.insert(best).second);
  }
  assert(free==(W)O.size()*stab);
  full+=raw*orbit;freeFull+=free*orbit;repSum+=O.size();
  cout<<lab<<" raw "<<raw<<" fixed incidences "<<fixedTotal<<" nonfree "<<nonfree.size()
      <<" marked "<<(raw+fixedTotal)/stab<<" free "<<O.size()<<'\n';
 }
 cout<<"global "<<full<<" free labels "<<freeFull<<" free marked "<<repSum<<'\n';
}
