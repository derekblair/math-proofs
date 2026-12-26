#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z=__uint128_t;
vector<Z> masks;
vector<int> by[66],order,stack;
vector<vector<int>> ps;
vector<bool> use;
map<int,long long> hist;
long long raw=0;
void cover(Z todo) {
 if(!todo){
   assert(++raw<=500000);
   int s=0;
   for(const auto &p:ps){
       bool ok=true;
       for(int i:stack)if(!use[p[i]]){ok=false;break;}
       s+=ok;
   }
   assert(s>=1);
   ++hist[s];
   return;
 }
 int k=-1;for(int i:order)if(todo>>i&1){k=i;break;}
 assert(k>=0);
 for(int i:by[k])if((todo&masks[i])==masks[i]){
   use[i]=true;stack.push_back(i);cover(todo^masks[i]);stack.pop_back();use[i]=false;
 }
}
int main(){
 int n,k;cin>>n>>k;assert(cin&&n==327&&k==128);
 masks.resize(n);use.assign(n,false);
 for(int j=0;j<n;++j){
     uint64_t h,l;cin>>h>>l;masks[j]=((Z)h<<64)|l;
     for(int i=0;i<66;++i)if(masks[j]>>i&1)by[i].push_back(j);
 }
 ps.assign(k,vector<int>(n));for(auto &p:ps)for(int &i:p)cin>>i;
 for(int i=0;i<66;++i)order.push_back(i);
 stable_sort(order.begin(),order.end(),[](int i,int j){return by[i].size()<by[j].size();});
 cover(((Z)1<<66)-1);
 cout<<"raw "<<raw<<'\n';
 for(auto [s,m]:hist){assert((m*s)%k==0);cout<<"stabilizer "<<s<<": "<<m<<" labeled "<<m*s/k<<" orbits\n";}
}
