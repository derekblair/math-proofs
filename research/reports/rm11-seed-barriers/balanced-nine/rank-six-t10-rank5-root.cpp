#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
#include <map>
#include <numeric>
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
 assert(r==5&&w==0);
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
    if(nz!=22||*min_element(Y.begin(),Y.end())< -14)continue;
    ++ok;
    Key K(12); K[0]=nz;
    for(int y:Y)K[1+(y+14)/2]++;
    roots[K]++;
    vector<int> SB{};
    for(int x:S)if(x){
      vector<int>A=SB;A.push_back(0);A.push_back(x);
      if(afrank(A)>int(SB.size()))SB.push_back(x);
    }
    assert(SB.size()==5);
    int off=0;
    auto phase=[&](int x){
     int j=find(S.begin(),S.end(),x)-S.begin();
     return q(x)^int((f>>j)&1);
    };
    for(int i=0;i<5;i++)if(phase(SB[i])!=phase(0))off|=1<<i;
    Row bins{};
    for(int a:P){
     int u=off;
     for(int i=0;i<5;i++)if(chi(a,SB[i])<0)u^=1<<i;
     int j=0;
     for(int b=0;b<N;b++)if((b&accumulate(D.begin(),D.end(),0))==0)bins[2*u+j++]=Y[a^b];
     assert(j==2);
    }
    Key hist(bins.begin(),bins.end());
    forms[hist]++;

   }
  };
  hit(1);
  cerr<<"w "<<w<<" rank "<<r<<" space";for(int x:D)cerr<<" "<<x;
  cerr<<" roots "<<nt<<" survived "<<ok<<"\n";
 }
 for(auto&[key,count]:roots){cerr<<"root "<<count;for(int i=0;i<(int)key.size();i++)cerr<<" "<<key[i];cerr<<"\n";}
 for(auto&[key,count]:forms){
  for(auto i:key) cout<<i<<" ";
  cout<<"\n";
 }
}
