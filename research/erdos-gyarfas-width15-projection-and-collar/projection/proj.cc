#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
using namespace std;
uint64_t countall=0,countdeg=0,countcanon=0,countwidth=0,countfree=0,countdis=0,countlift=0;
map<int,int> classes;
map<vector<int>,int> profiles;
vector<U> survivors;
vector<pair<int,int>> adj[32];
int Qn;
bool dyadic;
set<int> oddlens,alllens;
vector<U> oddsets;
U rot(U s,int r) {return r==0?s:(s<<r)|(s>>(32-r));}
bool can(U s) {
    U S=s,t=0;
    for(int i=0;i<32;i++) if((s>>i)&1u)t|=1u<<((-i)&31);
    for(int i=0;i<32;i++) if(min(rot(s,i),rot(t,i))<S)return false;
    return true;
}
int shortest() {
    int ans=100;
    for(int u=0;u<Qn;u++) {
        int d[64],q[64],h=0,t=0;
        fill(d,d+64,-1);d[2*u]=0;q[t++]=2*u;
        while(h<t) {
            int a=q[h++];
            if(a==2*u+1){ans=min(ans,d[a]);break;}
            if(d[a]>=ans)continue;
            for(auto [v,b]:adj[a/2]) {
                int x=2*v+((a&1)^b);
                if(d[x]<0) d[x]=d[a]+1,q[t++]=x;
            }
        }
    }
    return ans;
}
void cycles(int start,int u,U V,int len,int odd) {
    for(auto [v,b]:adj[u]) {
        if(v==start&&len>=3) {
            if(len==4||len==8||len==16||len==32) {dyadic=true;return;}
            alllens.insert(len);
            if(odd^b)oddsets.push_back(V),oddlens.insert(len);
        } else if(v>start&&!(V&(1u<<v))) {
            cycles(start,v,V|(1u<<v),len+1,odd^b);
            if(dyadic)return;
        }
    }
}
void one(U s) {
    countall++;
    U nb=rot(s,1)|rot(s,31)|rot(s,16);
    if(s&~nb)return;
    countdeg++;
    if(!can(s))return;
    countcanon++;
    int rep[32],sheet[32]={},id[32];
    for(int i=0;i<32;i++)rep[i]=i;
    for(int i=0;i<32;i++) if((s>>i)&1u) {int j=(i+15)&31;rep[j]=i;sheet[j]=1;}
    Qn=0;
    for(int i=0;i<32;i++)if(rep[i]==i)id[i]=Qn++;
    for(int i=0;i<Qn;i++)adj[i].clear();
    int V[32][32];for(int i=0;i<32;i++)fill(V[i],V[i]+32,-1);
    for(int i=0;i<32;i++){
        int j=(i+1)&31,a=id[rep[i]],b=id[rep[j]],p=sheet[i]^sheet[j];
        if(a==b)abort();
        if(V[a][b]>=0){if(V[a][b]!=p)abort();continue;}
        V[a][b]=V[b][a]=p;adj[a].push_back({b,p});adj[b].push_back({a,p});
    }
    for(int i=0;i<Qn;i++)if(adj[i].size()<2||adj[i].size()>3)abort();
    if(shortest()<15)return;
    countwidth++;
    dyadic=false;oddsets.clear();oddlens.clear();alllens.clear();
    for(int i=0;i<Qn;i++){cycles(i,i,1u<<i,1,0);if(dyadic)return;}
    countfree++;
    for(U a:oddsets)for(U b:oddsets)if(!(a&b))return;
    countdis++;
    if(alllens.count(3)||alllens.count(5)||oddlens.empty()||*oddlens.begin()!=15||*oddlens.rbegin()>17) abort();
    countlift++;
    auto m=__builtin_popcount(s);
    classes[m]++;
    vector<int> L(alllens.begin(),alllens.end());
    profiles[L]++;
    survivors.push_back(s);
}
void build(int q,U s,bool prev){
    if(q==31){one(s);return;}
    build(q+1,s,false);
    if(!prev)build(q+1,s|(1u<<((q*15)&31)),true);
}
int main(){
    build(2,1,false);
    cout<<"fixed-start matching words "<<countall<<" cubic "<<countdeg<<" canonical "<<countcanon
        <<" width "<<countwidth<<" no-powers "<<countfree<<" no-disjoint-ess "<<countdis<<" surface-input "<<countlift<<"\n";
    for(auto [m,n]:classes)cout<<"paired-vertices "<<m<<" "<<n<<"\n";
    for(auto &[L,n]:profiles){for(int x:L)cout<<x<<' ';cout<<"| "<<n<<"\n";}
    cout<<"masks ";
    for(U s:survivors)cout<<hex<<s<<" ";
    cout<<"\n";
}
