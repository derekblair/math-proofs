#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
#include <map>
#include <numeric>
#include <set>
using namespace std;
const int N=64;
int q(int a){return ((a&3)==3)^((a&12)==12)^((a&48)==48);}
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))&1);}
int sig(int a){return 1-2*q(a);}
using Row=array<int,64>;
using Key=vector<int>;
int afrank(const vector<int>& S){
 array<int,6> basis{};int r=0;
 for(int x:S)while(x){
  int b=bit_width(unsigned(x))-1;
  if(!basis[b]){basis[b]=x;++r;break;}x^=basis[b];
 }
 return r;
}
int main(int argc,char**argv){
 assert(argc==3);
 int w=atoi(argv[1]),r=atoi(argv[2]);
 assert((0<=w&&w<=2)&&r==5);
 int n=12-w;
 vector<vector<int>> B = (r==3) ? vector<vector<int>>{{1,4,16},{1,2,4}}:
                         (r==4) ? vector<vector<int>>{{1,2,4,16},{1,2,4,8}}:
                                  vector<vector<int>>{{1,2,4,8,16}};
 int C[64][64];
 for(int x=0;x<N;x++)for(int a=0;a<N;a++)C[x][a]=chi(a,x);
 map<Key,long long> forms;
 map<Key,long long> roots;
 for(auto D:B){
  vector<int>P{0},S{0};
  for(int e:D){int n=P.size();for(int i=0;i<n;i++)P.push_back(P[i]^e);}
  using A16=array<int,32>;
  vector<A16> group;
  auto B=[&](int x,int y){return q(P[x]^P[y])^q(P[x])^q(P[y]);};
  A16 X{};
  function<void(int)> lin=[&](int j){
   if(j==5){
    auto polar=[](int a,int b){return q(a^b)^q(a)^q(b);};
    vector<int> comp;
    for(int t=0;t<6;t++)if(find(D.begin(),D.end(),1<<t)==D.end())comp.push_back(1<<t);
    assert(comp.size()==1);
    int lifts=0;
    for(int x=0;x<64;x++){
     bool ok=true;
     for(int i=0;i<5;i++)if(polar(x,P[X[1<<i]])!=polar(comp[0],D[i])){ok=false;break;}
     lifts+=ok;
    }
    assert(lifts==2);
    for(int u=0;u<32;u++){
     A16 A{};for(int x=0;x<32;x++)A[x]=X[x]^u;
     group.push_back(A);
    }
    return;
   }
   for(int a=1;a<32;a++)if(find(X.begin(),X.begin()+(1<<j),a)==X.begin()+(1<<j)){
    bool good=true;
    for(int b=0;b<j;b++)if(B(X[1<<b],a)!=B(1<<b,1<<j)){good=false;break;}
    if(!good)continue;
    for(int x=0;x<(1<<j);x++)X[x+(1<<j)]=X[x]^a;
    lin(j+1);
   }
  };
  lin(0);
  set<pair<unsigned,unsigned>> orbit;
  long long orbits=0;
  long long nt=0,ok=0;
  int pairpos=0;
  vector<int> endpts;
  if(w==2){
   set<int> seen;
   for(int a=1;a<32;a++)if(!seen.count(a)){
    endpts.push_back(a);
    for(auto A:group)if(A[0]==0)seen.insert(A[a]);
   }
   assert((endpts==vector<int>{1,16})&&seen.size()==31);
  }else endpts={0};
  function<void(int)> hit=[&](int i){
   if((int)S.size()<n){
    for(;i<=(int)P.size()-(n-(int)S.size());i++){if(i==pairpos)continue;S.push_back(P[i]);hit(i+1);S.pop_back();}
    return;
   }
   if(afrank(S)!=r)return;
   for(unsigned f:{(1u<<w)-1}){
    // Fixed marked 0 for one flip, fixed marked pair for two flips.
    vector<int> T=S;
    if(w==2){
     auto u=find(T.begin(),T.end(),P[pairpos]);
     assert(u!=T.end());iter_swap(T.begin()+1,u);
    }
    Row Y{};
    for(int i=0;i<n;i++){
     const int c=sig(T[i])*(1+((f>>i)&1));
     for(int j=0;j<N;j++)Y[j]+=c*C[T[i]][j];
    }
    ++nt;
    int nz=0;
    for(int j=0;j<N;j++){nz+=Y[j]%3!=0;Y[j]=-8+sig(j)*Y[j];}
    if(nz>24||*min_element(Y.begin(),Y.end())< -14)continue;
    ++ok;
    assert(w==0?(nz==12||nz==18||nz==24):nz==(w==2?22:20));
    Key K(12); K[0]=nz;
    for(int y:Y)K[1+(y+14)/2]++;
    roots[K]++;
    vector<int> S0;unsigned S_mask=0,F_mask=0;
    for(int i=0;i<n;i++){
     int q=find(P.begin(),P.end(),T[i])-P.begin();
     S0.push_back(q); S_mask|=1u<<q;
     if(f>>i&1)F_mask|=1u<<q;
    }
    if(orbit.count({S_mask,F_mask}))continue;
    ++orbits;
    for(auto A:group){
     unsigned sa=0,fa=0;
     for(int i=0;i<n;i++){
      sa|=1u<<A[S0[i]];
      if(f>>i&1)fa|=1u<<A[S0[i]];
     }
     if((w==0&&(sa&1u))||fa==1u||(w==2&&(fa==3u||fa==65537u)))orbit.insert({sa,fa});
    }
    Row bins{};
    int j=0;
    for(int a:P)for(int b=0;b<N;b++)if((b&accumulate(D.begin(),D.end(),0))==0)
       bins[j++]=Y[a^b];
    assert(j==64);
    Key hist(bins.begin(),bins.end());
    forms[hist]++;

   }
  };
  for(int a:endpts){pairpos=a;S={0};if(a)S.push_back(P[a]);hit(1);}
  assert(orbit.size()==size_t(ok)&&group.size()==368640);
  assert(nt==(w==0?84630000:w==1?44259072:11615760));
  assert(ok==(w==0?125352:w==1?5120:7410)&&orbits==(w==1?5:15));

  cerr<<"w "<<w<<" rank "<<r<<" space";for(int x:D)cerr<<" "<<x;
  cerr<<" roots "<<nt<<" survived "<<ok<<" group "<<group.size()<<" orbits "<<orbits<<" covered "<<orbit.size()<<"\n";
 }
 for(auto&[key,count]:roots){cerr<<"root "<<count;for(int i=0;i<(int)key.size();i++)cerr<<" "<<key[i];cerr<<"\n";}
 for(auto&[key,count]:forms){
  for(auto i:key) cout<<i<<" ";
  cout<<"\n";
 }
}
