#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=__uint128_t;
vector<Z> by[66];
vector<int> ord;
long long nraw=0;
void exact(Z missing){
 if(!missing){if(++nraw>2000000)throw runtime_error("capped");return;}
 int p=-1;for(int i:ord)if((missing>>i)&1){p=i;break;}
 assert(p>=0);
 for(Z z:by[p])if((z&missing)==z)exact(missing^z);
}
int main(){
 for(int i=0;i<66;++i)ord.push_back(i);
 for(int c=0;c<10;++c){
    int k,n;cin>>k>>n;assert(cin&&k==c);
    for(auto &b:by)b.clear();
    for(int j=0;j<n;++j){
      uint64_t h,l;cin>>h>>l;Z z=((Z)h<<64)|l;
      for(int i=0;i<66;++i)if(z>>i&1)by[i].push_back(z);
    }
    sort(ord.begin(),ord.end(),[](int a,int b){return by[a].size()<by[b].size();});
    nraw=0; exact(((Z)1<<66)-1);
    cout<<c<<' '<<n<<' '<<nraw<<'\n';
 }
}
