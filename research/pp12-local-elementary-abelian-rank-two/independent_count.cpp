#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=__uint128_t;
using W=uint64_t;
struct Hash{size_t operator()(Z z)const{return hash<W>{}(z)^(hash<W>{}(z>>64)*0x9e3779b97f4a7c15ull);}};
struct Solver {
 vector<Z> by[66];vector<int> p;
 unordered_map<Z,W,Hash> memo;
 explicit Solver(const vector<Z>& bs) {
    for(int i=0;i<66;++i){p.push_back(i);for(Z b:bs)if(b>>i&1)by[i].push_back(b);}
    stable_sort(p.begin(),p.end(),[&](int x,int y){return by[x].size()<by[y].size();});
 }
 W count(Z left){
    if(!left)return 1;
    if(auto x=memo.find(left);x!=memo.end())return x->second;
    if(memo.size()>=300000)throw runtime_error("memo cap");
    int i=-1;
    for(int j:p)if(left>>j&1){i=j;break;}
    assert(i>=0);
    W k=0; for(Z m:by[i])if((m&left)==m)k+=count(left^m);
    return memo[left]=k;
 }
};
int main() {
 for(int i=0;i<9;++i){
    int c,n,a;cin>>c>>n>>a;assert(cin&&c==i);
    vector<Z> C;for(int j=0;j<n;++j){W h,l;cin>>h>>l;C.push_back(((Z)h<<64)|l);}
    constexpr Z all=((Z)1<<66)-1;
    W raw=Solver(C).count(all);
    Z b=0;
    for(int k=0;k<a;++k){
       vector<int> p(n);for(int &x:p)cin>>x;
       vector<int> todo(n,1);vector<Z> packs;
       for(int j=n-1;j>=0;--j)if(todo[j]){
          Z pack=0; bool good=true;
          for(int m=j;todo[m];m=p[m]) {
             todo[m]=0;
             if(pack&C[m])good=false;
             pack|=C[m];
          }
          if(good)packs.push_back(pack);
       }
       b+=Solver(packs).count(all);
    }
    assert(b%a==0);
    cout<<c<<' '<<n<<' '<<a<<' '<<raw<<' '<<(W)(b/a)<<'\n';
 }
}
