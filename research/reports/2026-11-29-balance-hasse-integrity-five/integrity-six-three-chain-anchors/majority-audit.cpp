#define MULTIPAIR_AUDIT
#include "multipair.cpp"
int main(){
 for(int n;cin>>n;){V D(n);for(auto &d:D)cin>>d;long long nodes=0;cout<<multipair(D,nodes)<<"\n";}
}
