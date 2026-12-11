#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
#include <set>
#include <map>
using namespace std;
using U=unsigned long long;
const int DIM=6,N=64;
int q(int a){return ((a&3)==3)^((a&12)==12)^((a&48)==48);}
int pc(int a){return popcount(unsigned(a))&1;}
int chi(int a,int x){return 1-2*pc(a&x);}
int sig(int a){return 1-2*q(a);}
using Row=array<int,64>;
using Key=vector<int>;
int affine_rank(const vector<int>& S){
 array<int,6> basis{}; int r=0;
 for(int x:S){x^=S.front();while(x){
   int b=bit_width(unsigned(x))-1;
   if(!basis[b]){basis[b]=x;++r;break;}x^=basis[b];
 }}
 return r;
}
int main(){
 map<Key,int> o;
 for(int cfg=0;cfg<3;cfg++){
  // cfg 0/1: six deletions, affine rank3/4. cfg 2: two deletions and two flips.
  int r=(cfg==0)?3:(cfg==1)?4:2;
  int k=(cfg==2)?4:6;
  int n0=(cfg==2)?16:24;
  set<U> spaces{1};
  for(int i=0;i<r;i++){
   set<U> nu;
   for(U D:spaces)for(int x=1;x<64;x++)if(!(D>>x&1)){
    U F=D;
    for(U m=D;m;m&=m-1)F|=1ULL<<(x^countr_zero(m));
    nu.insert(F);
   }
   spaces=move(nu);
  }
  long long tries=0,good=0,count=0;
  for(U D:spaces){
   vector<int> P,S{0};
   for(U m=D&~1ULL;m;m&=m-1)P.push_back(countr_zero(m));
   function<void(int)> hit=[&](int from){
    if(int(S.size())!=k){
      for(int i=from;i<=int(P.size())-(k-int(S.size()));i++){S.push_back(P[i]);hit(i+1);S.pop_back();}
      return;
    }
    if(affine_rank(S)!=r)return;
    vector<unsigned> wm;
    if(cfg!=2)wm={0};else for(unsigned m=0;m<(1u<<k);m++)if(popcount(m)==2)wm.push_back(m);
    for(unsigned fm:wm){
      ++tries;
      Row Y{};int nz=0;
      for(int a=0;a<64;a++){
       int h=0;
       for(int j=0;j<k;j++)h+=sig(S[j])*chi(a,S[j])*(1+int(fm>>j&1));
       nz+=h%3!=0;
       Y[a]=-8+sig(a)*h;
      }
      if(nz!=n0)continue;
      if(any_of(Y.begin(),Y.end(),[](int a){return a< -14||a>10;}))continue;
      ++good;vector<int> Z;for(int i=0;i<k;i++)if(!(fm>>i&1))Z.push_back(S[i]);
      for(unsigned pm=0;pm<(1u<<(Z.size()-1));++pm){
       Key row(1+13*4);row[0]=cfg;
       for(int a=0;a<64;a++){
        int h=chi(a,Z[0]);
        for(unsigned j=1;j<Z.size();j++)h+=(1-2*int(pm>>(j-1)&1))*chi(a,Z[j]);
        assert(!(h&1));
        ++row[1+4*((Y[a]+14)/2)+abs(h)/2];
       }
       o[row]++;++count;
      }
    }
   };
   hit(0);
  }
  cerr<<cfg<<" spaces "<<spaces.size()<<" tries "<<tries<<" good "<<good<<" root pairs "<<count<<"\n";
 }
 for(auto &[x,n]:o){
  cout<<x[0]<<' '<<n;
  for(unsigned i=1;i<x.size();i++)if(x[i])cout<<' '<<i-1<<':'<<x[i];
  cout<<'\n';
 }
}
