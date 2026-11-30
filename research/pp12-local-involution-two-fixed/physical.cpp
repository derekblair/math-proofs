#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using Z=__uint128_t;
struct Hash{size_t operator()(Z z)const{
 return hash<U>{}((U)z)^(hash<U>{}((U)(z>>64))*0x9e3779b97f4a7c15ull);
}};
constexpr int H=3840,N=2480;
constexpr Z all=((Z)1<<66)-1;
Z target=all;
int Eu[66],Ev[66],I[12][12];
int g(int x){return x<10?(x^1):x;}
int low(Z z){return (U)z?__builtin_ctzll((U)z):64+__builtin_ctzll((U)(z>>64));}
vector<array<int,6>> bases(N);
vector<Z> masks(N);
vector<uint16_t> P((size_t)N*H);
int get(int h,int i){return P[(size_t)h*N+i];}
U code(vector<int> q){
 sort(q.begin(),q.end()); U x=0;
 assert(q.size()==5);
 for(int i:q){assert(0<=i&&i<N);x=(x<<12)+(i+1);}
 return x;
}
U raw(){
 vector<Z> B[5];
 for(Z x:masks){
   int k=-1,n=0;
   for(Z m=x;m;m&=m-1){int i=low(m);
      if(Ev[i]==10){assert(Eu[i]<10);++n;
       int j=Eu[i]/2;assert(k<0||k==j);k=j;}
   }
   assert(n==2&&k>=0);B[k].push_back(x);
 }
 unordered_map<Z,int,Hash> left;
 for(Z a:B[0])for(Z b:B[1])if(!(a&b))++left[a|b];
 U s=0;
 for(Z a:B[2])for(Z b:B[3])if(!(a&b))
  for(Z c:B[4])if(!((a|b)&c)){
     auto it=left.find(target^(a|b|c));if(it!=left.end())s+=it->second;
  }
 return s;
}
unordered_set<U> bad;
U totalFix=0;
struct Branch{
 vector<pair<Z,vector<int>>> A;
 vector<int> bins[66],order,S;
 explicit Branch(int h){
  vector<bool> visited(N);
  for(int i=0;i<N;++i)if(!visited[i]){
    vector<int> q;Z mask=0;bool ok=true;
    for(int j=i;!visited[j];j=get(h,j)){
      visited[j]=true;q.push_back(j);
      if(mask&masks[j])ok=false;
      mask|=masks[j];
    }
    if(!ok)continue;
    int k=A.size();A.push_back({mask,q});
    for(Z m=mask;m;m&=m-1)bins[low(m)].push_back(k);
  }
  for(Z m=target;m;m&=m-1)order.push_back(low(m));
  stable_sort(order.begin(),order.end(),[&](int a,int b){return bins[a].size()<bins[b].size();});
 }
 void expand(Z m){
   if(!m){assert(++totalFix<=100000);bad.insert(code(S));return;}
   int e=-1;for(int i:order)if(m>>i&1){e=i;break;}
   for(int j:bins[e]){
      auto &[f,ids]=A[j];
      if((m&f)!=f)continue;
      size_t n=S.size();S.insert(S.end(),ids.begin(),ids.end());
      expand(m^f);S.resize(n);
   }
 }
};
int main(){
 int n,h;cin>>n>>h;assert(cin&&n==N&&h==H);
 int i=0;
 for(int v=0;v<12;++v)for(int u=0;u<v;++u){
   I[u][v]=I[v][u]=i;Eu[i]=u;Ev[i++]=v;
 }
 for(int u=0;u<12;u+=2)target^=(Z)1<<I[u][u+1];
 unordered_map<Z,int,Hash> ids;
 for(int i=0;i<N;++i){
    Z a=0,b=0;
    for(int &e:bases[i]){
      cin>>e;assert(cin&&0<=e&&e<66);
      a|=(Z)1<<e;b|=(Z)1<<I[g(Eu[e])][g(Ev[e])];
    }
    assert(!(a&b)&&((a|b)&target)==(a|b));
    masks[i]=a|b;
    assert(ids.emplace(a,i).second&&ids.emplace(b,i).second);
 }
 int unit=0;
 for(int h=0;h<H;++h){
    int p[12],T[66];
    for(int &u:p)cin>>u;
    for(int i=0;i<66;++i)T[i]=I[p[Eu[i]]][p[Ev[i]]];
    bool id=true;
    for(int i=0;i<N;++i){
      Z m=0;for(int e:bases[i])m|=(Z)1<<T[e];
      int j=ids.at(m);P[(size_t)h*N+i]=j;id&=(i==j);
    }
    if(id)++unit;else Branch(h).expand(target);
 }
 assert(unit==1&&totalFix==21504);
 U r=raw(),free=r-bad.size();
 assert(r==21774336&&bad.size()==5376);
 unordered_set<U> covered;
 int a;
 while(cin>>a){
    vector<int> v(5);v[0]=a;for(int j=1;j<5;++j)cin>>v[j];
    Z m=0;for(int i:v){assert(0<=i&&i<N&&!(m&masks[i]));m|=masks[i];}assert(m==target);
    U key=code(v),minv=~(U)0;assert(!bad.count(key));
    int fix=0;
    for(int h=0;h<H;++h){
       auto u=v;for(int &i:u)i=get(h,i);
       U k=code(u);minv=min(minv,k);fix+=k==key;
    }
    assert(fix==1&&covered.insert(minv).second);
 }
 assert(free==covered.size()*H);
 cout<<"labeled "<<r<<" total fixed incidences "<<totalFix<<" nonfree "<<bad.size()<<'\n';
 cout<<"free "<<free<<" disjoint free orbits "<<covered.size()<<'\n';
}
