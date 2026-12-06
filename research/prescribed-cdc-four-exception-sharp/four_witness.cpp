#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct S{U f,b; auto operator<=>(const S&) const=default;};
struct K{U a,b; bool operator==(const K&)const=default;};
size_t mix(U h,U q){return h^(q+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2));}
struct Hash{size_t operator()(S s)const{return mix(s.f,s.b);} size_t operator()(K s)const{return mix(s.a,s.b);}};
int P[24][4],bits[24][16],profil[24][64],palette[3][64],permInv[24];
unordered_map<K,U,Hash> memo;

void init(){
 array<int,4>b={0,1,2,3};int t=0;
 do {
  for(int i=0;i<4;i++)P[t][i]=b[i];
  for(int z=0;z<16;z++)for(int i=0;i<4;i++)if(z>>i&1)bits[t][z]|=1<<b[i];
  for(int z=0;z<64;z++){
   int v[4]={z&3,(z>>2)&3,(z>>4)&3,0};v[3]=1^v[0]^v[1]^v[2];
   int u[4]={};for(int i=0;i<4;i++)u[b[i]]=v[i];
   profil[t][z]=u[0]+4*u[1]+16*u[2];
  }
  t++;
 }while(next_permutation(b.begin(),b.end()));
 for(int t=0;t<24;t++)for(int p=0;p<24;p++){
  bool good=true;for(int j=0;j<4;j++)if(P[t][P[p][j]]!=j)good=false;
  if(good)permInv[t]=p;
 }
 int c[3][4]={{0,1,2,3},{0,2,1,3},{0,3,2,1}};
 for(int p=0;p<3;p++)for(int z=0;z<64;z++)
  palette[p][z]=c[p][z&3]+4*c[p][z>>2&3]+16*c[p][z>>4&3];
}
U conv(U a,U b){
 if(popcount(a)+popcount(b)>64)return ~U(0);
 U z=0;
 for(;a;a&=a-1)for(U p=b;p;p&=p-1)z|=U(1)<<(countr_zero(a)^countr_zero(p));
 return z;
}
U trans(U a,int p){U z=0;for(;a;a&=a-1)z|=U(1)<<palette[p][countr_zero(a)];return z;}
U color(U a,U b){
 if(a>b)swap(a,b);
 if(auto it=memo.find({a,b});it!=memo.end())return it->second;
 U q=conv(trans(a,1),trans(b,2))|conv(trans(a,2),trans(b,1));
 memo[{a,b}]=q;
 return q;
}
S rpt(S a,int p){
 S z{};
 for(U q=a.f;q;q&=q-1)z.f|=U(1)<<profil[p][countr_zero(q)];
 for(int q=0;q<16;q++)z.b|=((a.b>>(3*q))&7)<<(3*bits[p][q]);
 return z;
}
int digits(U a,int i){return a>>(3*i)&7;}
S product(S a,S b,U f){
 S z{f,0};
 for(int m=1;m<16;m++)z.b|=U(min({4,digits(a.b,m)+digits(b.b,m),1+digits(a.b,15^m)+digits(b.b,15^m)}))<<(3*m);
 return z;
}
bool robust(S a,S b){
 for(int m=1;m<15;m++)if(digits(a.b,m)+digits(b.b,m)<4)return false;
 return true;
}
int canonical(S a,S &z){
 z=a;int t=0;
 for(int p=1;p<24;p++){auto q=rpt(a,p);if(q<z){z=q;t=p;}}
 return t;
}
#include <queue>
#include <functional>
struct Parent{int a,b,pa,pb;};
int main(){
 init();
 string x,c;
 vector<S> have;
 unordered_map<S,int,Hash> pos;
 while(cin>>x>>c){
  S z{stoull(x,nullptr,16),0};for(int m=0;m<16;m++)z.b|=U(c[m]-'0')<<(3*m);
  pos[z]=have.size();have.push_back(z);
 }
 vector<vector<pair<S,int>>> orb(have.size());
 for(int j=0;j<have.size();j++)for(int p=0;p<24;p++){
  auto z=rpt(have[j],p);
  if(find_if(orb[j].begin(),orb[j].end(),[&](auto v){return v.first==z;})==orb[j].end())orb[j].emplace_back(z,p);
 }
 array<int,5> by{};
 vector<array<int,4>> badPairs;
 for(int i=0;i<have.size();i++)for(int j=0;j<=i;j++)
   for(auto [b,p]:orb[j]){
    S a=have[i];if(a.f&b.f)continue;
    unsigned exp=0;bool ok=true;
    for(int m=1;m<15&&ok;m++){
      int q=digits(a.b,m)+digits(b.b,m);
      if(q>=4)continue;
      if(q<3){ok=false;break;}
      if(popcount(unsigned(m))==1)exp|=m;
      else if(popcount(unsigned(m))==3)exp|=15^m;
      else ok=false;
    }
    if(ok){by[popcount(exp)]++;badPairs.push_back({i,j,p,int(exp)});}
   }
 cout<<"COUNTS";for(auto n:by)cout<<" "<<n;cout<<endl;
 const int inf=1000000000;
 vector<int> dist(have.size(),inf),fini;
 vector<Parent> parent(have.size());
 priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> queue;
 S f{2,0},z;
 for(int m=0;m<16;m++)if(m&1)f.b|=U(1)<<(3*m);
 int p=canonical(f,z);
 int seed=pos.at(z);
 dist[seed]=1; parent[seed]={-1,0,p,0}; queue.emplace(1,seed);
 while(!queue.empty()){
   auto [d,i]=queue.top();queue.pop();
   if(dist[i]!=d)continue;
   fini.push_back(i);
   for(auto j:fini)for(auto [Y,q]:orb[j]){
     auto f=color(have[i].f,Y.f);
     if(f==~U(0))continue;
     auto p=canonical(product(have[i],Y,f),z);
     auto k=pos.at(z);
     if(d+dist[j]<dist[k]){
       dist[k]=d+dist[j];parent[k]={i,j,p,q};queue.emplace(dist[k],k);
     }
   }
 }
 cout<<"REACHED "<<fini.size()<<endl;
 map<int,int> frequency;
 for(auto e:badPairs)frequency[dist[e[0]]+dist[e[1]]]++;
 cout<<"MINIMUM-LEAF HISTOGRAM";for(auto [n,v]:frequency)cout<<" "<<n<<":"<<v;cout<<endl;
 int best=inf;array<int,4> chosen{};
 for(auto e:badPairs)if(dist[e[0]]+dist[e[1]]<best){best=dist[e[0]]+dist[e[1]];chosen=e;}
 auto [i,j,q,m]=chosen;
 function<void(int,int)> emit=[&](int u,int r){
   auto a=parent[u];
   int s=0;for(int k=0;k<24;k++){bool good=true;for(int l=0;l<4;l++)if(P[k][l]!=P[r][P[a.pa][l]])good=false;if(good)s=k;}
   if(a.a<0){cout<<P[s][0];return;}
   cout<<"(";emit(a.a,s);cout<<",";
   int v=0;for(int k=0;k<24;k++){bool good=true;for(int l=0;l<4;l++)if(P[k][l]!=P[s][P[a.pb][l]])good=false;if(good)v=k;}
   emit(a.b,v);cout<<")";
 };
 cout<<"MIN LEAVES "<<best<<" EXCEPT "<<m<<" ID "<<i<<" "<<j<<" "<<q<<endl;
 cout<<hex<<"TARGET "<<have[i].f<<" "<<have[i].b<<" "<<rpt(have[j],q).f<<" "<<rpt(have[j],q).b<<dec<<endl;
 emit(i,0);cout<<endl;emit(j,q);cout<<endl;
}
