#include <unordered_map>
#include <string>
using TEdge=pair<int,int>;
vector<vector<TEdge>> allTrees(int m){
 vector<vector<TEdge>> T{{{0,m},{1,m},{2,m}}};
 for(int u=3;u<m;u++){
  vector<vector<TEdge>> N;int mid=m+u-2;
  for(auto x:T){
   for(int j=0;j<x.size();j++){
    auto [a,b]=x[j];auto y=x;
    y[j]={a,mid};y.push_back({b,mid});y.push_back({u,mid});N.push_back(move(y));
   }
  }
  T=move(N);
 }
 return T;
}
array<int,8> power3={1,3,9,27,81,243,729,2187};
bool supported(vector<M> const&dnf,int m){
 string key(power3[m],'0');
 vector<array<int,7>> triples;
 for(int q=0;q<power3[m];q++){
  array<int,7> dig{};M mm{};int x=q;
  for(int i=0;i<m;i++){dig[i]=x%3;x/=3;mm[dig[i]]|=1<<i;}
  bool bad=false;for(auto t:dnf)if(le(t,mm)){bad=true;break;}
  if(!bad){triples.push_back(dig);key[q]='1';}
 }
 static unordered_map<string,bool> memo;
 if(auto it=memo.find(key);it!=memo.end())return it->second;
 auto check=[&]()->bool{
  if(m<=1)return !triples.empty();
  if(m==2)return any_of(triples.begin(),triples.end(),[](auto a){return a[0]!=a[1];});
  if(triples.empty())return false;
  vector<unsigned __int128> flags(power3[m],0);
  for(int q=0;q<power3[m];q++){
   array<int,7> near{};int x=q;for(int i=0;i<m;i++)near[i]=x%3,x/=3;
   for(auto leaf:triples){
    int k=0;for(int j=0;j<m;j++)k|=(int(leaf[j]!=near[j])<<j);
    flags[q]|=(unsigned __int128)(1)<<k;
   }
  }
  static array<vector<vector<TEdge>>,8> all;
  if(all[m].empty())all[m]=allTrees(m);
  int n=m-2;
  unsigned __int128 full=(m==7?~(unsigned __int128)(0):((unsigned __int128)(1)<<(1<<m))-1);
  for(auto const&E:all[m]){
   array<int,7> pendant{};
   vector<pair<int,int>> internal;
   array<int,5> deg{};
   for(auto [x,y]:E){
    if(x<m)swap(x,y);
    assert(x>=m);
    int A=(x-m)*3+deg[x-m]++;
    if(y<m)pendant[y]=A;
    else {int B=(y-m)*3+deg[y-m]++;internal.push_back({A,B});}
   }
   vector<unsigned __int128> done(1<<internal.size());
   array<int,15> slot{};
   auto visit=[&](auto const&self,int u)->void{
    if(u==n){
     int q=0,b=0,i=0;
     for(int j=0;j<m;j++)q+=slot[pendant[j]]*power3[j];
     for(auto [a,c]:internal)b|=int(slot[a]!=slot[c])<<i++;
     done[b]|=flags[q];
     return;
    }
    array<int,3>P{0,1,2};
    do {
      for(int i=0;i<3;i++)slot[3*u+i]=P[i];
      self(self,u+1);
    } while(u>0&&next_permutation(P.begin(),P.end()));
   };
   visit(visit,0);
   if(any_of(done.begin(),done.end(),[&](auto w){return w!=full;}))return false;
  }
  return true;
 };
 bool z=check();
 if(z&&getenv("SUPPORT_CERT")){
  static ofstream out(getenv("SUPPORT_CERT"));
  out << m << ' ' << key << '\n';
 }
 if(memo.size()<100000)memo.emplace(move(key),z);
 return z;
}
bool supportGate(vector<M> const&events,int width){
 int W=0;for(auto e:events)W|=e[0]|e[1]|e[2];
 if(W==0)return events.empty();
 vector<int> keep;
 if(popcount(unsigned(W))<=width){keep.push_back(W);}
 else {
  for(int X=W;X;X=(X-1)&W)if(popcount(unsigned(X))==width)keep.push_back(X);
 }
 for(int K:keep){
  vector<M> pro;
  for(auto m:events){
   M e{};int V=K;
   for(int j=0;V;V&=V-1,j++){
    int i=countr_zero(unsigned(V));
    for(int a=0;a<3;a++)e[a]|=((m[a]>>i)&1)<<j;
   }
   pro.push_back(e);
  }
  pro=small(move(pro));
  if(supported(pro,popcount(unsigned(K))))return true;
 }
 return false;
}
