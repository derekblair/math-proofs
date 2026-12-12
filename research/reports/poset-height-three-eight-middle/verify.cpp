// Standalone replay: delete sinks; count the oriented pair by adding its arc.
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=__uint128_t;
using Mask=uint32_t;
U parse(string s) { U z=0; for(char c:s) z=z*10+(c-'0'); return z; }
struct Counter {
    vector<Mask> successor;
    unordered_map<Mask,U> memo{{0,1}};
    U count(Mask remain) {
        if(auto m=memo.find(remain); m!=memo.end()) return m->second;
        U value=0;
        for(auto todo=remain;todo;todo &= todo-1) {
            auto j=__builtin_ctz(todo);
            if((successor[j]&remain)==0) value+=count(remain^(Mask(1)<<j));
        }
        memo.emplace(remain,value);
        return value;
    }
};
int main() {
    int s,m,n,x,y,cnt=0;
    string f,t;
    while(cin>>s>>m>>n>>x>>y>>f>>t) {
        assert(n<32); // n! then fits in 128 bits
        vector<int>L(n),R(n);
        for(int i=0;i<n;i++) cin>>L[i]>>R[i];
        Counter base;
        base.successor.resize(n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(R[i]<L[j]) base.successor[i]|=Mask(1)<<j;
        Mask full=(Mask(1)<<n)-1;
        Counter withPair;
        withPair.successor=base.successor;
        withPair.successor[x]|=Mask(1)<<y;
        assert(base.count(full)==parse(t));
        assert(withPair.count(full)==parse(f));
        ++cnt;
        if(cnt%250==0) cerr<<cnt<<" checked\n";
    }
    cout<<cnt<<" checked exactly by sink deletion and one added precedence arc\n";
}
