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
 assert((w==0||w==1||w==4||w==2)&&r==4);
 int n=10-w;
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
  using A16=array<int,16>;
  vector<A16> group;
  auto B=[&](int x,int y){return q(P[x]^P[y])^q(P[x])^q(P[y]);};
  A16 X{};
  function<void(int)> lin=[&](int j){
   if(j==4){
    auto polar=[](int a,int b){return q(a^b)^q(a)^q(b);};
    vector<int> comp;
    for(int t=0;t<6;t++)if(find(D.begin(),D.end(),1<<t)==D.end())comp.push_back(1<<t);
    assert(comp.size()==2);
    array<vector<int>,2> extensions;
    for(int k=0;k<2;k++)for(int x=0;x<64;x++){
     bool ok=true;
     for(int i=0;i<4;i++)if(polar(x,P[X[1<<i]])!=polar(comp[k],D[i])){ok=false;break;}
     if(ok)extensions[k].push_back(x);
    }
    assert(extensions[0].size()==4&&extensions[1].size()==4);
    bool liftable=false;
    for(int e:extensions[0])for(int f:extensions[1])
     liftable|=polar(e,f)==polar(comp[0],comp[1]);
    assert(liftable); // Full Gram matrix is the original nonsingular polar matrix.
    for(int u=0;u<16;u++){
     A16 A{};for(int x=0;x<16;x++)A[x]=X[x]^u;
     group.push_back(A);
    }
    return;
   }
   for(int a=1;a<16;a++)if(find(X.begin(),X.begin()+(1<<j),a)==X.begin()+(1<<j)){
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
  function<void(int)> hit=[&](int i){
   if((int)S.size()<n){
    for(;i<=(int)P.size()-(n-(int)S.size());i++){S.push_back(P[i]);hit(i+1);S.pop_back();}
    return;
   }
   if(afrank(S)!=r)return;
   for(unsigned f=0;f<(1u<<n);f++)if(popcount(f)==w){
    Row Y{};
    for(int i=0;i<n;i++){
     const int c=sig(S[i])*(1+((f>>i)&1));
     for(int j=0;j<N;j++)Y[j]+=c*C[S[i]][j];
    }
    ++nt;
    int nz=0;
    for(int j=0;j<N;j++){nz+=Y[j]%3!=0;Y[j]=-8+sig(j)*Y[j];}
    if(nz>26||*min_element(Y.begin(),Y.end())< -14)continue;
    ++ok;
    assert(nz==(w==0?16:w==2?20:24));
    Key K(10); K[0]=nz;
    for(int y:Y)K[1+(y+14)/2]++;
    roots[K]++;
    vector<int> S0;unsigned S_mask=0,F_mask=0;
    for(int i=0;i<n;i++){
     int q=find(P.begin(),P.end(),S[i])-P.begin();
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
     if(sa&1u)orbit.insert({sa,fa});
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
  hit(1);
  assert(orbit.size()==size_t(ok));
  bool degenerate=D==vector<int>{1,2,4,16};
  if(w==0)assert(ok==(degenerate?60:0)&&orbits==(degenerate?1:0));
  if(w==1)assert(ok==(degenerate?2376:1620)&&orbits==(degenerate?3:1));
  if(w==2)assert(ok==1440&&orbits==(degenerate?4:1));
  if(w==4)assert(ok==(degenerate?288:0)&&orbits==(degenerate?1:0));

  cerr<<"w "<<w<<" rank "<<r<<" space";for(int x:D)cerr<<" "<<x;
  cerr<<" roots "<<nt<<" survived "<<ok<<" group "<<group.size()<<" orbits "<<orbits<<" covered "<<orbit.size()<<"\n";
 }
 for(auto&[key,count]:roots){cerr<<"root "<<count;for(int i=0;i<(int)key.size();i++)cerr<<" "<<key[i];cerr<<"\n";}
 for(auto&[key,count]:forms){
  for(auto i:key) cout<<i<<" ";
  cout<<"\n";
 }
}
