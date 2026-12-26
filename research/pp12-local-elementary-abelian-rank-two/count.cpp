#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=uint64_t;
struct Solver {
 vector<vector<pair<Z,int>>> by;
 unordered_map<Z,Z> memo;
 Solver(int n,const vector<Z>& masks):by(n) {
    unordered_map<Z,int> mult;
    for(Z m:masks)mult[m]++;
    for(auto [m,c]:mult)for(int i=0;i<n;++i)if(m>>i&1)by[i].push_back({m,c});
 }
 Z count(Z left) {
    if(!left)return 1;
    if(auto it=memo.find(left);it!=memo.end())return it->second;
    if(memo.size()>=300000)throw runtime_error("memo cap");
    int i=-1,sz=1000000000;
    for(Z x=left;x;x&=x-1){
        int k=__builtin_ctzll(x),n=0;
        for(auto [m,c]:by[k])if((m&left)==m)n++;
        if(!n){memo[left]=0;return 0;}
        if(n<sz){sz=n;i=k;}
    }
    Z a=0;
    for(auto [m,c]:by[i])if((left&m)==m)a+=c*count(left^m);
    return memo[left]=a;
 }
};
int main(){
  int T;cin>>T; assert(T==9);
  for(int ty=0;ty<T;++ty){
    int label,n,l,a;cin>>label>>n>>l>>a;assert(label==ty&&n<64);
    vector<Z> masks(l);for(Z &m:masks)cin>>m;
    Z all=(1ull<<n)-1;
    Solver raw(n,masks);Z total=raw.count(all),peak=raw.memo.size();
    __uint128_t sumfix=0;
    int ah=0;
    for(int h=0;h<a;++h){
      vector<int> p(l);for(auto &i:p)cin>>i;
      vector<bool> seen(l);
      vector<Z> allowed;
      for(int i=0;i<l;++i)if(!seen[i]){
        Z z=0; int j=i;bool ok=true;
        do{
          assert(!seen[j]);seen[j]=true;
          if(z&masks[j])ok=false;
          z|=masks[j];j=p[j];
        } while(j!=i);
        if(ok)allowed.push_back(z);
      }
      if(allowed==masks){++ah;sumfix+=total;continue;}
      Solver fx(n,allowed);
      sumfix+=fx.count(all);peak=max(peak,(Z)fx.memo.size());
    }
    assert(ah==1 && sumfix%a==0 && sumfix/a<=total);
    cout<<label<<' '<<n<<' '<<l<<' '<<a<<' '<<total<<' '<<(Z)(sumfix/a)<<' '<<peak<<endl;
  }
}
