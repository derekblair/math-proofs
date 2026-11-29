#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
using namespace std;
using A=array<unsigned,12>;
unsigned bit(int x){return 1u<<x;}
int bc(unsigned x){return __builtin_popcount(x);}
int first(unsigned x){return __builtin_ctz(x);}
int main(int argc,char**argv){
 int N,M; if(!(cin>>N>>M))return 1;
 vector<pair<int,A>>charts(N);
 for(auto &[id,C]:charts){cin>>id;for(int u=0;u<9;u++)cin>>C[u];}
 vector<array<uint64_t,4>> totals(N);
 for(int k=0;k<M;k++){
  int s,c,t;cin>>s>>c>>t;A E={};
  for(int j=0;j<21;j++){int a,b;cin>>a>>b;E[a]|=bit(b);E[b]|=bit(a);}
  // Stable original coordinate convention: marked old 0..7, marked ghost 8..10,
  // unmarked old 11. This embedding never identifies those classes.
  for(int ch=0;ch<N;ch++){
   const auto &[id,C]=charts[ch]; if(argc>1 && id!=stoi(argv[1]))continue; A close={};
   for(int u=0;u<9;u++){
    close[u]=C[u]|bit(u);
    for(unsigned z=C[u];z;z&=z-1)close[u]|=C[first(z)];
   }
   array<int,9> old={0,1,2,3,4,5,6,7,11};
   stable_sort(old.begin(),old.end(),[&](int a,int b){return bc(E[a]&(255u|bit(11)))>bc(E[b]&(255u|bit(11)));});
   array<int,12> p{};unsigned sat=0;
   for(int u=0;u<8;u++)if(bc(E[u])==3+(t==u))sat|=bit(u);
   // For an assigned saturated root, upper-bound possible physical contacts
   // in its separated pool, giving unassigned old contacts full benefit.
   function<void(int,unsigned,unsigned)> go=[&](int i,unsigned rem,unsigned known){
    if(i==9){
     for(unsigned z=sat;z;z&=z-1){
      const int u=first(z),x=p[u];
      if(bc(C[x])!=2)continue;
      unsigned peers=0;
      for(unsigned zz=(sat&~bit(u))&~E[u];zz;zz&=zz-1){
       const int y=p[first(zz)];
       if(!(close[x]&bit(y)))peers|=bit(y);
      }
      int d=bc(peers);
      if(d>2 || (d==2 && !(C[first(peers)]&(peers&(peers-1)))))return;
     }
     auto P=p;for(int j=8;j<11;j++)P[j]=j+1;
     A B={};
     for(int z=0;z<12;z++)for(unsigned V=E[z];V;V&=V-1)B[P[z]]|=bit(P[first(V)]);
     cout << "R " << id << ' ' << P[11] << ' ' << (t<0?-1:P[t]);
     for(unsigned a:B)cout<<' '<<a;
     cout<<'\n';
     totals[ch][3]++;return;
    }
    int u=old[i];
    for(unsigned cand=rem;cand;cand&=cand-1){
     int x=first(cand),d=bc(C[x]);
     bool ok=true;
     for(unsigned z=E[u]&known;z;z&=z-1) if(C[x]&bit(p[first(z)])){ok=false;break;}
     if(!ok)continue;
     totals[ch][0]++;
     if(sat&bit(u)){
      // m = chart-old owners at distance >=3.
      int sz=3+9-bc(close[x]), cap=(d==2?3:d==3?1:d==4?0:-1);
      if(c && t==u)cap=(d==2?2:-1);
      int possible=bc(E[u]);
      for(unsigned z=E[u]&known;z;z&=z-1)if(close[x]&bit(p[first(z)]))possible--;
      if(cap<0||sz-possible>cap)continue;
     }
     totals[ch][1]++;
     if(sat&bit(u))for(unsigned z=(sat&known)&~E[u];z;z&=z-1){
       int y=p[first(z)];
       if((d>=3 || bc(C[y])>=3 || t==u || t==first(z)) && !(close[x]&bit(y))){ok=false;break;}
     }
     if(!ok)continue;
     // Already assigned roots may lose possible separated contacts when u is set.
     p[u]=x;unsigned K=known|bit(u);
     for(unsigned z=K&sat;z;z&=z-1){
      int v=first(z),y=p[v],d=bc(C[y]);
      int cap=(d==2?(v==t?2:3):d==3?1:d==4?0:12);
      int nc=bc(E[v]);
      for(unsigned zz=E[v]&K;zz;zz&=zz-1)if(close[y]&bit(p[first(zz)]))nc--;
      if(12-bc(close[y])-nc>cap){ok=false;break;}
     }
     if(!ok)continue;
     totals[ch][2]++;go(i+1,rem^bit(x),K);
    }
   };
   go(0,511,0);
  }
 }
 for(int ch=0;ch<N;ch++) {cout<<charts[ch].first;for(auto t:totals[ch])cout<<' '<<t;cout<<'\n';}
}
