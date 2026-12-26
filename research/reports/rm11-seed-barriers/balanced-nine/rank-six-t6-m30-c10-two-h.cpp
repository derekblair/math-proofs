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
 assert(argc==2);int cap=atoi(argv[1]);assert(cap==8);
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
  set<vector<int>> out;
  for(auto [om,zm]:patterns){
   auto a=~(om|zm);
   for(int p=1;p<32;p++){
    int cc=0,zz=0;bool okay=true;
    for(int x=0;x<32;x++){
     if(om>>x&1){
      if(a>>(x^p)&1){okay=false;break;}
      if(zm>>(x^p)&1)++cc;
     }
     if((zm>>x&1)&&(zm>>(x^p)&1))++zz;
    }
    if(!okay||cc>12||cc%2||(cc>0&&cc<4))continue;
    assert(!(zz&1));
    int minw=popcount(om)+2*popcount(a)+2*cc;
    for(int wt=minw;wt<=minw+2*zz;wt+=4){
     int th=4*wt-88+2*k-9*cc;
     if(th<0||th%3||th/3>8)continue;
     out.insert({wt,th/3,cc});
    }
   }
  }
  set<vector<int>> changed;
  for(auto [om,zm]:patterns){
   unsigned dm=~(om|zm);
   int minw=popcount(om)+2*popcount(dm);
   for(int p=1;p<32;p++){
    int oo=0,od=0,oz=0,dd=0,dz=0,zz=0;
    auto ty=[&](int x){return (om>>x&1)?0:(dm>>x&1)?1:2;};
    for(int x=0;x<32;x++)if(x<(x^p)){
      int a=ty(x),b=ty(x^p);if(a>b)swap(a,b);
      if(a==0&&b==0)oo++;else if(a==0&&b==1)od++;
      else if(a==0&&b==2)oz++;else if(a==1&&b==1)dd++;
      else if(a==1&&b==2)dz++;else zz++;
    }
    if(dd)continue;
    for(int c2=0;c2<=zz;c2++){
      int n2=oo+dz+zz-c2;
      int n4=c2;
      int C0=abs(16-3*n2+3*n4);
      if(C0!=4&&C0!=8)continue;
      int d=C0*C0/16;
      int ns=od+oz+4*n2+16*n4-d;
      if(ns<0||ns%9)continue;
      int cc=ns/9;
      if(cc>11)continue;
      for(int b=0;b<=oz;b++){
        int wt=minw+2*(dz+zz+c2+b);
        int th=4*wt-88+2*k-9*cc-d;
        if(th<0||th%3||th/3>8)continue;
        changed.insert({wt,th/3,cc,d});
      }
    }
   }
  }
  set<vector<int>> two;
  for(auto [om,zm]:patterns){
   unsigned dm=~(om|zm);
   int minw=popcount(om)+2*popcount(dm);
   auto ty=[&](int x){return (om>>x&1)?0:(dm>>x&1)?1:2;};
   for(int p=1;p<32;p++)for(int l=1;l<32;l++)if(popcount(unsigned(p&l))%2==0)for(int c0=0;c0<2;c0++){
    int aa[3][3]{},bb[3][3]{};
    for(int x=0;x<32;x++)if(x<(x^p)){
      int a=ty(x),b=ty(x^p);if(a>b)swap(a,b);
      if((popcount(unsigned(x&l))%2)==c0)aa[a][b]++;else bb[a][b]++;
    }
    if(aa[1][1]||bb[0][1])continue;
    int cB=bb[0][2];
    for(int n4=0;n4<=aa[2][2];n4++){
      int n2=aa[0][0]+aa[1][2]+aa[2][2]-n4;
      int n1=aa[0][1]+aa[0][2];
      assert(n1+n2+n4==8);
      int L=n1-2*n2+4*n4;
      for(int t=-cB;t<=cB;t+=2){
       int a=abs(L+3*t),b=abs(L-3*t);
       if((a!=4&&a!=8)||(b!=4&&b!=8))continue;
       int d=(a*a+b*b)/16;
       int H=n1+4*n2+16*n4+9*cB-d;
       if(H<0||H%9||H/9>10)continue;
       int cc=H/9;
       for(int extra=0;extra<=aa[0][2]+2*bb[2][2];extra++){
        // The extra count relaxes the parity condition on the B pairs.
        int wt=minw+2*(aa[1][2]+aa[2][2]+n4+cB+extra);
        int th=4*wt-88+2*k-9*cc-d;
        if(th<0||th%3||th/3>8)continue;
        two.insert({wt,th/3,cc,d});
       }
      }
    }
   }
  }
  for(auto &x:out)cout<<"tuple "<<k<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" 0 0"<<endl;
  for(auto &x:changed)cout<<"tuple "<<k<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3]<<" 1"<<endl;
  for(auto &x:two)cout<<"tuple "<<k<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3]<<" 2"<<endl;
  cout.flush();
 }
}
