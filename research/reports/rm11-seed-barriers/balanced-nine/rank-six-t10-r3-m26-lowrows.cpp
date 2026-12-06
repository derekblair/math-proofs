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
int main(int argc,char**argv){
 assert(argc==2);int cap=atoi(argv[1]);assert(cap==6);
 for(int k=2;k<=6;k+=2){
  set<pair<unsigned,unsigned>> patterns;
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

  if(k==2){
   unsigned D=(1u<<0)|(1u<<2)|(1u<<4)|(1u<<8)|(1u<<16)|(1u<<30);
   unsigned O=0x55555555u^D;
   patterns={{O,~(O|D)}};
  }
set<unsigned> spaces;
for(int p=1;p<32;p++)for(int q=p+1;q<32;q++)
 spaces.insert(1u|(1u<<p)|(1u<<q)|(1u<<(p^q)));
assert(spaces.size()==155);
array<map<array<int,4>,unsigned long long>,5> out;
array<uint64_t,5> lifts{};
for(auto [om,zm]:patterns){
 unsigned dm=~(om|zm);

 for(unsigned T:spaces){
  array<array<int,4>,8> X{};
  int cidx=0;
  for(unsigned free=~0u;free;){
   int x=countr_zero(free),j=0;
   for(unsigned b=T;b;b&=b-1){
    int y=x^countr_zero(b);
    X[cidx][j++]=y;
    free&=~(1u<<y);
   }
   ++cidx;
  }
  vector<int> O;
  unsigned omH=0;
  for(int a=0;a<32;a++){
   bool inside=true;
   for(unsigned b=T;b;b&=b-1)
    if(popcount(unsigned(a&countr_zero(b)))&1){inside=false;break;}
   if(inside)omH|=1u<<a;else O.push_back(a);
  }
  assert(O.size()==24);
  vector<vector<int>> terms;vector<int> cur;
  function<void(int)> ext=[&](int i){
   terms.push_back(cur);if(int(cur.size())==6-k)return;
   for(;i<(int)O.size();i++){cur.push_back(O[i]);ext(i+1);cur.pop_back();}
  };
  ext(0);
  vector<unsigned> hcos;
  for(unsigned free=~omH;free;){
   int x=countr_zero(free);unsigned U=0;
   for(unsigned v=omH;v;v&=v-1)U|=1u<<(x^countr_zero(v));
   hcos.push_back(U);free&=~U;
  }
  assert(hcos.size()==3);
  for(auto& S:terms){
   int l=S.size();
   unsigned TS=0;for(int a:S)TS|=1u<<a;
   // The first Fourier sign is fixed by a global sign.
   for(int sg=0;sg<(1<<max(0,l-1));sg++){
    R t{};
    for(int x=0;x<32;x++)
     for(int j=0;j<l;j++){
      int e=(popcount(unsigned(x&S[j]))&1)^(j>0?(sg>>(j-1)&1):0);
      t[x]+=1-2*e;
     }
    array<array<array<int,4>,3>,8> table{};
    array<int,8>L{};
    bool ok=true;
    for(int i=0;i<8;i++){
     for(int c=-1;c<=1;c++){
      array<int,4> P{};bool good=true;
      for(int j=0;j<4;j++){
       int x=X[i][j],r=(t[x]+c+7)%3-1;
       if((om>>x&1)&&!r){good=false;break;}
       if((dm>>x&1)&&r){good=false;break;}
       P[j]=(om>>x&1)?r:-2*r;
      }
      if(good)table[i][L[i]++]=P;
     }
     if(!L[i]){ok=false;break;}
    }
    if(!ok)continue;
    R v{};
    function<void(int,int)> rec=[&](int i,int opt){
     if(i<8){
      for(int k=0;k<L[i];k++){
       int extra=0;
       for(int j=0;j<4;j++){
        int x=X[i][j],u=table[i][k][j];
        v[x]=u;
        extra+=(zm>>x&1)&&u;
       }
       rec(i+1,opt+extra);
      }
      return;
     }
     auto W=v;fw(W);lifts[l]++;
     int f=0,g=0,zg=0;unsigned tw=0;
     for(int a=0;a<32;a++){
      int z=abs(W[a]);
      if(omH>>a&1){
       if(z!=0&&z!=4&&z!=8)return;
       f+=z==8;zg+=z==0;
      }else if(TS>>a&1){if(z!=4&&z!=8)return;}
      else{if(z!=0&&z!=12)return;g+=z==12;if(z==12)tw|=1u<<a;}
     }
     for(unsigned U:hcos)if(popcount(U&(tw|TS))>6)return;
     if(f>6)return;
     int wt=popcount(om)+2*popcount(dm)+2*opt;
     out[l][{wt,f,g,zg}]++;
    };
    rec(0,0);
   }
  }
 }
}


for(int l=0;l<=6-k;l++){
 cout<<"H terms "<<l<<" tested "<<lifts[l]<<'\n';
 for(auto [a,n]:out[l])cout<<"tuple "<<k<<' '<<l<<' '<<a[0]<<' '<<a[1]<<' '<<a[2]<<' '<<a[3]<<' '<<n<<'\n';
}
}
}
