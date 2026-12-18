#include <array>
#include <algorithm>
#include <cassert>
#include <functional>
#include <iostream>
#include <vector>
#include <map>
#include <cstdint>
#include <cstdlib>
#include <bit>
#include <set>
using namespace std;
using R=array<int,32>;
void fw(R& a){for(int b=1;b<32;b*=2)for(int x=0;x<32;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
int affine_rank(vector<int> S){
 int r=0;array<int,5> B{};for(int x:S){x^=S[0];while(x){int j=bit_width(unsigned(x))-1;if(!B[j]){B[j]=x;++r;break;}x^=B[j];}}return r;
}
int main(int argc,char**argv){
 assert(argc==2);int cap=atoi(argv[1]);assert(cap==4);
 set<pair<unsigned,unsigned>> patterns;
 for(int k=4;k<=cap;k++){
  unsigned long long tries=0,y=0,n0=0;
  map<vector<int>,long long> count;
  for(int r=1;r<=min(k-1,5);r++){
   vector<int>B{0},C,D;
   for(int j=0;j<r;j++)B.push_back(1<<j);
   for(int j=0;j<(1<<r);j++)if(find(B.begin(),B.end(),j)==B.end())D.push_back(j);
   if(int(D.size())<k-int(B.size()))continue;
   function<void(int)> pick=[&](int lo){
    if(int(B.size()+C.size())<k){
      for(int i=lo;i<=int(D.size())-(k-int(B.size()+C.size()));i++){C.push_back(D[i]);pick(i+1);C.pop_back();}
      return;
    }
    for(unsigned signs=0;signs<(1u<<C.size());signs++){
     R g{};unsigned supp=0;
     for(int b:B){g[b]=1;supp|=1u<<b;}
     for(unsigned i=0;i<C.size();i++){g[C[i]]=1-2*int(signs>>i&1);supp|=1u<<C[i];}
     fw(g);vector<int>P;
     for(int i=0;i<32;i++){g[i]=(g[i]+64)%3-1;if(g[i])P.push_back(i);}
     int n=P.size(),hint=36-k-n;
     if(hint<0||hint%3||hint/3>n)continue;
     ++n0;
     int flips=hint/3;
     function<void(int,int)> assign=[&](int start,int left){
      if(left){
        for(int j=start;j<=n-left;j++){
         int x=P[j];g[x]*=-2;assign(j+1,left-1);g[x]/=-2;
        }return;
      }
      ++tries;R w=g;fw(w);
      for(int x=0;x<32;x++)if(abs(w[x])!=((supp>>x&1)?2:6))return;
      unsigned om=0,zm=0;for(int x=0;x<32;x++){if(abs(g[x])==1)om|=1u<<x;if(!g[x])zm|=1u<<x;}patterns.insert({om,zm});
      ++y;vector<int> key{k,r,n,flips};count[key]++;
     };
     assign(0,flips);
    }
   };
   pick(0);
  }
  cout<<"k "<<k<<" admissible "<<n0<<" lifts "<<tries<<" pass "<<y<<'\n';
  for(auto const& [a,b]:count){
   cout<<"profile";for(int x:a)cout<<' '<<x;cout<<' '<<b<<'\n';
  }
  cout.flush();
 }

 assert(patterns.size()==64);
 cout<<"patterns "<<patterns.size()<<endl;
 for(int w:{26}){
  int k=(w-24)/2;
  map<pair<int,int>,long long> out;
  long long tested=0;
  for(auto [om,zm]:patterns){
   vector<int> B,F,Z,C;
   for(int x=0;x<32;x++)if(om>>x&1){auto N=B;N.push_back(x);if(B.empty()||affine_rank(N)==int(B.size()))B=N;else F.push_back(x);}
   for(int x=0;x<32;x++)if(zm>>x&1)Z.push_back(x);
   assert(B.size()+F.size()==16&&Z.size()==12);
   vector<R> forms;
   for(unsigned s=0;s<(1u<<F.size());s++){
    R v{};for(int a:B)v[a]=1;
    for(unsigned t=0;t<F.size();t++)v[F[t]]=1-2*int(s>>t&1);
    fw(v);forms.push_back(v);
   }
   function<void(int)> picks=[&](int lo){
    if(int(C.size())<k){
     for(int j=lo;j<=int(Z.size())-k+int(C.size());j++){C.push_back(Z[j]);picks(j+1);C.pop_back();}
     return;
    }
    for(unsigned s=0;s<(1u<<k);s++){
     R v{};for(int j=0;j<k;j++)v[C[j]]=2-4*int(s>>j&1);
     fw(v);
     for(auto &a:forms){
      ++tested;array<int,4>N{};bool good=true;unsigned D0=0,D12=0;
      for(int z=0;z<32;z++){
        int t=abs(a[z]+v[z]);if(t>12||t%4){good=false;break;}N[t/4]++;
        if(!t)D0|=1u<<z;if(t==12)D12|=1u<<z;
      }
      if(good&&N[0]+N[3]==16&&N[2]==2&&N[3]==2){
       unsigned m=D0|D12;int d=0;
       for(int k=1;k<32;k++){
         unsigned B=0;for(int z=0;z<32;z++)if(popcount(unsigned(z&k))%2==0)B|=1u<<z;
         if(m==B||m==~B){d=k;break;}
       }
       if(!d)continue;
       out[{0,0}]++;
      }
     }
    }
   };
   picks(0);
  }

  assert(out.empty()&&tested==1572864);
  cout<<"weight "<<w<<" counts";
  for(auto [bc,n]:out)cout<<' '<<bc.first<<','<<bc.second<<'='<<n;
  cout<<" tested "<<tested<<endl;
 }
}
