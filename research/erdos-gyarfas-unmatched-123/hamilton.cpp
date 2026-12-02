#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
constexpr int n=29,L=n-1;
using G=array<U,n>;
U ok=0;
using Num=uint64_t;
Num visits=0;
bool forbidden2(const G& a,int v,int e,U used,int l){
    if(l==2)return (a[v]&a[e]&~used)!=0;
    if(l==1)return (a[v]&(1u<<e))!=0;
    for(U p=a[v]&~used;p;p&=p-1){int j=__builtin_ctz(p);if(forbidden2(a,j,e,used|(1u<<j),l-1))return true;}return false;
}
bool bad_portal(const G &a,int v,U used,int l){
    if(v==L)return ((ok>>l)&1u)==0;
    for(U p=a[v]&~used;p;p&=p-1){int j=__builtin_ctz(p);if(bad_portal(a,j,used|(1u<<j),l+1))return true;}return false;
}
array<vector<int>,n> chords;
bool addok(G& a,int i,int j){
    U seen=(1u<<i)|(1u<<j);
    for(int d:{3,7,15})if(forbidden2(a,i,j,seen,d))return false;
    a[i]|=1u<<j;a[j]|=1u<<i;
    if(bad_portal(a,0,1,0)){a[i]^=1u<<j;a[j]^=1u<<i;return false;}
    return true;
}
bool dfs(G&a){
    ++visits;
    int p=-1,best=100;
    array<vector<int>,n> avail;
    for(int i=0;i<n;i++){
        if(__builtin_popcount(a[i])>=(i==0||i==L?2:3))continue;
        for(int j:chords[i])if(!(a[i]>>j&1u) && ((j!=0&&j!=L)||__builtin_popcount(a[j])==1)){
            G t=a;
            if(addok(t,i,j))avail[i].push_back(j);
        }
        int c=(int)avail[i].size();
        if(!c)return false;
        if(c<best){p=i;best=c;}
    }
    if(p==-1){
        cout<<"HARD "<<visits<<": ";for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(a[i]>>j&1u)cout<<i<<"-"<<j<<" ";cout<<"\n";return true;
    }
    for(int j:avail[p]){a[p]|=1u<<j;a[j]|=1u<<p;if(dfs(a))return true;a[p]^=1u<<j;a[j]^=1u<<p;}
    return false;
}
int main(){
    string s;
    while(getline(cin,s)){
        istringstream in(s);ok=0;int x;
        while(in>>x)ok|=1u<<x;
        assert(ok>>L&1);
        G a{};for(int i=0;i<L;i++){a[i]|=1u<<(i+1);a[i+1]|=1u<<i;}
        for(auto &v:chords)v.clear();
        for(int i=0;i<n;i++)for(int j=i+2;j<n;j++){
            int d=j-i;
            if((ok>>(L+1-d)&1u)&&d!=3&&d!=7&&d!=15){chords[i].push_back(j);chords[j].push_back(i);}
        }
        visits=0;bool found=dfs(a);
        cout<<"PROFILE "<<s<<" | visits="<<visits<<" found="<<found<<endl;
    }
}
