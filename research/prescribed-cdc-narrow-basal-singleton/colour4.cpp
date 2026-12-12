#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Perm=array<int,64>;
const U full=~U(0);
Perm L,R,tau;
vector<Perm> perms;
template<class H> void each(U f,H h){for(;f;f&=f-1)h(countr_zero(f));}
U image(U f,Perm const&p){U g=0;each(f,[&](int i){g|=U(1)<<p[i];});return g;}
U shift(U f,int j){
 if(j&1)f=((f&0x5555555555555555ull)<<1)|((f>>1)&0x5555555555555555ull);
 if(j&2)f=((f&0x3333333333333333ull)<<2)|((f>>2)&0x3333333333333333ull);
 if(j&4)f=((f&0x0f0f0f0f0f0f0f0full)<<4)|((f>>4)&0x0f0f0f0f0f0f0f0full);
 if(j&8)f=((f&0x00ff00ff00ff00ffull)<<8)|((f>>8)&0x00ff00ff00ff00ffull);
 if(j&16)f=((f&0x0000ffff0000ffffull)<<16)|((f>>16)&0x0000ffff0000ffffull);
 if(j&32)f=(f<<32)|(f>>32);
 return f;
}
int support(U f){
 int S=0;
 each(f,[&](int i){
  unsigned p=i>>3,v=i&7;
  S|=p|v|((popcount(p)%2||(popcount(v)%2==0))?8:0);
 });
 return S;
}
bool pure(U f){
 if(popcount(f)%4)return false;
 for(int d:{1,2,3,4,5,6})if(shift(f,d)==f&&shift(f,d<<3)==f)return true;
 return false;
}
void init(){
 for(int i=0;i<64;i++){int p=i>>3,v=i&7;L[i]=v*8+p;R[i]=v*8+(p^v);tau[i]=p*8+(p^v);}
 array<int,4> a{0,1,2,3};
 do{
  Perm p;
  for(int i=0;i<64;i++){
   unsigned h=i>>3,l=i&7;
   h|=(popcount(h)%2)<<3;l|=(1^(popcount(l)%2))<<3;
   int H=0,V=0;for(int j=0;j<4;j++){H|=(h>>j&1)<<a[j];V|=(l>>j&1)<<a[j];}
   p[i]=(H&7)*8+(V&7);
  }
  perms.push_back(p);
 }while(next_permutation(a.begin(),a.end()));
}
struct Raw{U f;array<U,64> trans;};
Raw entry(U f){
 Raw r{f,{}};U p=image(f,R);
 for(int i=0;i<64;i++)r.trans[i]=shift(p,i);
 return r;
}
struct State{U f,left;int S;vector<Raw> orbit;};
vector<State> states;
unordered_map<U,int> idx;
int add(U f){
 if(auto i=idx.find(f);i!=idx.end())return i->second;
 if(pure(f)){idx.emplace(f,-1);return -1;}
 vector<U> orbit;for(auto const&p:perms)orbit.push_back(image(f,p));
 sort(orbit.begin(),orbit.end());orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());
 U c=orbit.front();int j=states.size();State s{c,image(c,L),support(c),{}};
 for(U v:orbit){idx.emplace(v,j);s.orbit.push_back(entry(v));}
 states.push_back(move(s));
 return j;
}
U join(U left,Raw const&right){
 U s=0;each(left,[&](int x){s|=right.trans[x];});
 return s|image(s,tau);
}
int main(int argc,char**argv){
 if(argc!=5)return 2;init();
 ofstream recipes(argv[4]);
 for(int i=0;i<4;i++)add(U(1)<<(i==3?0:(1<<i)));
 vector<array<int,3>> tr;
 uint64_t count=0,ok=0,full_ok=0,period_side=0;
 for(int i=0;i<states.size();i++){
  U left=states[i].left;int s=states[i].S;
  for(int j=0;j<=i;j++){
   vector<Raw> B=states[j].orbit; // insertion can move states
   for(auto const&r:B){
    ++count;U h=join(left,r);
    int k=add(h);if(k<0)continue;++ok;
    recipes<<hex<<states[i].f<<" "<<r.f<<" "<<h<<dec<<"\n";
    if(states[k].S==15){++full_ok;tr.push_back({k,i,j});}
    if(popcount(h)==popcount(left)&&popcount(unsigned(support(r.f)))>1)return 3;
   }
  }
 }
 sort(tr.begin(),tr.end());tr.erase(unique(tr.begin(),tr.end()),tr.end());
 vector<vector<pair<int,int>>> arc(states.size());
 for(auto [k,i,j]:tr)arc[k].push_back({i,j});
 vector<int> order(states.size()),N(states.size()),depth(states.size()),pads(states.size());
 iota(order.begin(),order.end(),0);
 sort(order.begin(),order.end(),[](int i,int j){return pair{popcount(states[i].f),states[i].f}<pair{popcount(states[j].f),states[j].f};});
 ofstream out(argv[1]),rows(argv[2]),trans(argv[3]);
 uint64_t by[5]{},lit[5]{},nPad=0;int maxN=0,maxD=0;
 for(int i:order){
  auto const&u=states[i];int n=popcount(unsigned(u.S));++by[n];lit[n]+=u.orbit.size();
  if(n==4){
   for(int k=0;k<4;k++)if(join(u.left,entry(U(1)<<(k==3?0:1<<k)))==u.f)++pads[i];
   if(pads[i]>1)return 4;
   nPad+=pads[i];
   int weight=1+2*pads[i];
   for(auto [j,k]:arc[i]){
    bool a=states[j].S==15,b=states[k].S==15;
    auto size=popcount(u.f),sj=popcount(states[j].f),sk=popcount(states[k].f);
    if((a&&sj==size)||(b&&sk==size)){
     if(a&&b)return 5;
     if((a?j:k)!=i)return 6;
     continue;
    }
    if((a&&!N[j])||(b&&!N[k]))return 7;
    N[i]=max(N[i],weight+(a?N[j]:0)+(b?N[k]:0));
    depth[i]=max(depth[i],int(a&&b)+max(a?depth[j]:0,b?depth[k]:0));
   }
   if(!N[i])return 8;
   maxN=max(maxN,N[i]);maxD=max(maxD,depth[i]);
  }
  out<<hex<<u.f<<dec<<" "<<n<<" "<<pads[i]<<" "<<N[i]<<" "<<depth[i]<<"\n";
 }
 for(int i=0;i<states.size();i++)for(auto const&p:states[i].orbit)rows<<hex<<p.f<<" "<<states[i].f<<dec<<"\n";
 for(auto [k,i,j]:tr)trans<<hex<<states[k].f<<" "<<states[i].f<<" "<<states[j].f<<dec<<"\n";
 cout<<"canonical classes ";for(int k=1;k<=4;k++)cout<<by[k]<<" ";cout<<" literal ";for(int k=1;k<=4;k++)cout<<lit[k]<<" ";cout<<endl;
 cout<<"fork probes "<<count<<" admissible "<<ok<<" full "<<full_ok<<" distinct full triples "<<tr.size()<<endl;
 cout<<"full support nonempty plateau marks "<<nPad<<" maximum charged J vertices "<<maxN<<" binary branching depth "<<maxD<<endl;
}
