#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z=uint64_t;
vector<Z> masks;
vector<vector<int>> mapv,by;
vector<int> sel;
map<int,int> histogram;
long long raw=0,can=0;
void run(Z todo){
 if(!todo){
    assert(++raw<=7500000);
    auto s=sel;sort(s.begin(),s.end());
    int stab=0;
    for(const auto &a:mapv){
       auto q=s;for(int &i:q)i=a[i];sort(q.begin(),q.end());
       if(q<s)return;
       if(q==s)++stab;
    }
    ++can;++histogram[stab];
    if(stab==1){
        for(unsigned j=0;j<s.size();++j)cout<<(j?" ":"")<<s[j];
        cout<<'\n';
    }
    return;
 }
 int e=-1,h=100000;
 for(Z z=todo;z;z&=z-1){
   int i=__builtin_ctzll(z),n=0;
   for(int j:by[i])if((masks[j]&todo)==masks[j])++n;
   if(!n)return;
   if(n<h){h=n;e=i;}
 }
 assert(e>=0);
 for(int j:by[e])if((masks[j]&todo)==masks[j]){
    sel.push_back(j);run(todo^masks[j]);sel.pop_back();
 }
}
int main(){
 int n,m,k;cin>>n>>m>>k;assert(cin&&n==21&&m==399&&k==576);
 masks.resize(m);by.assign(n,{});
 for(int i=0;i<m;++i){
   cin>>masks[i];for(int j=0;j<n;++j)if(masks[i]>>j&1)by[j].push_back(i);
 }
 mapv.assign(k,vector<int>(m));for(auto &a:mapv)for(int &u:a)cin>>u;
 run((1ull<<n)-1);
 assert(raw==7191936&&can==13341);
 cerr<<"raw "<<raw<<" canonical "<<can<<'\n';
 for(auto [s,n]:histogram)cerr<<"stabilizer "<<s<<": "<<n<<'\n';
}
