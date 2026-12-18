#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=uint64_t;
vector<Z> masks;
vector<vector<int>> actions, bins;
vector<int> mk;
int type;
long long raw=0,reps=0;
void run(Z missing){
 if(!missing){
    if(++raw>2000000)throw runtime_error("raw cover cap");
    auto order=mk;sort(order.begin(),order.end());
    for(const auto &g:actions){
        auto w=order;for(int &i:w)i=g[i];
        sort(w.begin(),w.end());
        if(w<order)return;
    }
    cout<<type;for(int i:order)cout<<' '<<i;cout<<'\n';
    ++reps;
    return;
 }
 int min_count=100000, best=-1;
 for(Z x=missing;x;x&=x-1){
    int i=__builtin_ctzll(x),c=0;
    for(int j:bins[i])if((missing&masks[j])==masks[j])++c;
    if(!c)return;
    if(c<min_count){min_count=c;best=i;}
 }
 for(int j:bins[best])if((missing&masks[j])==masks[j]){
    mk.push_back(j);
    run(missing^masks[j]);mk.pop_back();
 }
}
int main(){
 int N;cin>>N;assert(N==9);
 for(int c=0;c<N;++c){
    int n,m,k;cin>>type>>n>>m>>k;assert(cin&&type==c&&n<64);
    masks.assign(m,0);bins.assign(n,{});
    for(int j=0;j<m;++j){cin>>masks[j];for(int i=0;i<n;++i)if(masks[j]>>i&1)bins[i].push_back(j);}
    actions.assign(k,vector<int>(m));for(auto &g:actions)for(int &j:g)cin>>j;
    if(type!=4&&type!=8)continue;
    raw=0;reps=0;run((1ull<<n)-1);
    cerr<<type<<' '<<n<<' '<<m<<' '<<k<<' '<<raw<<' '<<reps<<'\n';
 }
}
