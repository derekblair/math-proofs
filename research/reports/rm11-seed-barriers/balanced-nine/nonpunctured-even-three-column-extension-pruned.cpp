#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int dot(int a,int b){return popcount(unsigned(a&b))&1;}
struct Basis{
 array<int,8>B{}; int rank=0;
 void add(int x){while(x){int j=bit_width(unsigned(x))-1;if(!B[j]){B[j]=x;++rank;return;}x^=B[j];}}
 bool perp(int v)const{for(int x:B)if(dot(v,x))return false;return true;}
};
unsigned feasible(const vector<int>&H){
 Basis R;array<bool,256>D{};int m=H.size();for(int h:H){R.add(h);D[h]=true;}
 unsigned f=0;
 if(R.rank<=6)f|=1;
 if(R.rank<=6 || (R.rank==7&&m<=24))f|=2;
 if(R.rank<=6&&m<=13)f|=8;
 if((R.rank<=6&&m<=21)||(R.rank<=7&&m<=13))return f|4;
 if(m<=12){
  int l=0;array<int,256>L{};
  for(unsigned i=0;i<H.size();i++)for(unsigned j=i+1;j<H.size();j++){
   int h=H[i]^H[j];if(h<=H[j]||!D[h])continue;
   ++l;if(++L[H[i]]>1||++L[H[j]]>1||++L[h]>1)return f;
  }
  if(l==m-R.rank)return f|4;
 }
 return f;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);unsigned n=0;uint64_t total=0, checked=0, pairCount=0, pruned=0;
 map<int,uint64_t> rcount,counts;array<uint64_t,16> flags{};string s;
 while(getline(cin,s)){
  if(!s.starts_with("code "))continue;
  int id;istringstream in(s.substr(5));in>>id;
  array<int,26>P{};array<int,256> used{};int x=0,dup=0;
  for(int &p:P){assert(in>>p&&p>0&&used[p]<2);if(used[p]++){assert(!dup);dup=p;}x^=p;}
  assert(x==0);++n;
  vector<int>N,V18,V16;
  for(int d=1;d<256;d++){
   int w=0;for(int p:P)w+=dot(p,d);
   assert(w==10||w==12||w==14||w==16||w==18);
   if(w==10)N.push_back(d);
   if(w==16)V16.push_back(d);
   if(w==18)V18.push_back(d);
  }
  assert(V18.size()<=64);
  array<uint64_t,256> mask{};
  for(int z=0;z<256;z++)for(unsigned i=0;i<V18.size();i++)if(dot(z,V18[i]))mask[z]|=1ull<<i;
  for(unsigned ip=0;ip<P.size();ip++)for(unsigned iq=ip+1;iq<P.size();iq++){
   const int p=P[ip],q=P[iq],u=p^q;
   if(dup&&p!=dup&&q!=dup)continue;
   // With one repeated parent column use its first occurrence, unless removing both.
   if(dup&&p!=q&&((p==dup&&find(P.begin(),P.end(),p)!=P.begin()+ip)||
                  (q==dup&&find(P.begin(),P.end(),q)!=P.begin()+iq)))continue;
   ++pairCount;
   vector<int>F;for(int d:V18)if(!dot(p,d)||!dot(q,d))F.push_back(d);
   if(!feasible(F)){++pruned;continue;}
   const uint64_t none=~(mask[p]|mask[q]);
   const auto odd=mask[u];
   vector<int>A;
   for(int a=1;a<256;a++)if(used[a]<=int(a==p)+int(a==q)&&!(mask[a]&none))A.push_back(a);
   for(unsigned j=0;j<A.size();j++)for(unsigned k=j+1;k<A.size();k++){
    const int a=A[j],b=A[k],c=a^b^u;
    if(c<=b||used[c]>int(c==p)+int(c==q)||(mask[c]&none))continue;
    if(odd&mask[a]&mask[b])continue;
    auto delta=[&](int d){return dot(a,d)+dot(b,d)+dot(c,d)-dot(p,d)-dot(q,d);};
    // New weight eight cannot be produced except from weight-ten parents.
    bool min10=false,ok=true;
    for(int d:N){int t=delta(d);if(t<0){ok=false;break;}min10|=t==0;}
    if(!ok)continue;
    // If no old weight-ten word stays ten, an old weight-twelve word may drop.
    if(!min10)for(int d=1;d<256&&!min10;d++)if(delta(d)<0){
     int w=0;for(int z:P)w+=dot(z,d);
     if(w==12)min10=true;
    }
    if(!min10)continue;
    vector<int>H;for(int d:V18)if(delta(d)==0)H.push_back(d);
    for(int d:V16)if(delta(d)==2)H.push_back(d);
    sort(H.begin(),H.end());
    if(total%271==0){
     ++checked;
     for(int d=1;d<256;d++){
      int w=dot(a,d)+dot(b,d)+dot(c,d);
      for(unsigned v=0;v<P.size();v++)if(v!=ip&&v!=iq)w+=dot(P[v],d);
      assert(w>=10&&w<=18&&w%2==0);
      assert((w==18)==binary_search(H.begin(),H.end(),d));
     }
    }
    ++total;Basis R;for(int d:H)R.add(d);
    rcount[R.rank]++;counts[H.size()]++;
    unsigned f=feasible(H);flags[f]++;
    if(f)cout<<"cover "<<id<<" p,q "<<p<<','<<q<<" child "<<a<<','<<b<<','<<c
             <<" c9 "<<H.size()<<" rank "<<R.rank<<" flags "<<f<<'\n';
   }
  }
 }
 assert(n==35323);
 cout<<"parent pairs "<<pairCount<<" impossible surviving old weight18 geometry "<<pruned<<'\n';
 cout<<"parent codes "<<n<<" eligible 2-to-3 split occurrences "<<total<<" literal controls "<<checked<<'\n';
 for(auto [r,m]:rcount)cout<<"C9 rank "<<r<<" count "<<m<<'\n';
 for(auto [r,m]:counts)cout<<"C9 size "<<r<<" count "<<m<<'\n';
 for(unsigned j=0;j<16;j++)if(flags[j])cout<<"flags "<<j<<" count "<<flags[j]<<'\n';
}
