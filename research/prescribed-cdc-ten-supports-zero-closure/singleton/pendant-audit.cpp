#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <cassert>
#include <vector>
using namespace std;
using F=array<int,6>; using W=array<int,7>;using Tags=array<int,9>;using Tr=array<uint8_t,7>;
struct Profile{array<uint8_t,9> hues;array<uint8_t,8> pins;};
vector<Profile> ps[2][3];
bool rank_good(Tags T,W word){
 array<int,9> c{};
 for(int d=0;d<5;d++)c[T[d+4]]=word[d+1];
 for(int u=1;u<=3;u++)for(int v=1;v<=3;v++){
  if(u==word[0]||v==word[6])continue;
  c[T[0]]=u^word[0];c[T[1]]=u;c[T[2]]=v^word[6];c[T[3]]=v;
  array<int,9> s;
  int k=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(i||j!=1){
   s[k]=(c[k]<<(2*i))^(c[k]<<(2*j));++k;
  }
  bool yes=true;
  for(int f=1;f<256;f++){
   bool ann=true;
   for(int x:s)if(popcount(unsigned(x&f))&1){ann=false;break;}
   if(ann){yes=false;break;}
  }
  if(yes)return true;
 }
 return false;
}
int encode(W q){int key=0;for(int x:q)key=key*3+x-1;return key;}
vector<pair<W,Tr>> paths(F f,int special,int rootHue){
 vector<pair<W,Tr>> out;
 W start{};start[6]=rootHue;
 auto walk=[&](auto self,int j,int b,W q,Tr t)->void{
  unsigned allowed=j==special||f[j]==2?14:f[j]==0?1<<b:14^(1<<b);
  for(int a=1;a<=3;a++)if(allowed>>a&1){
   t[j]=3*(a-1)+b-1;
   if(j==0){q[0]=a;out.emplace_back(q,t);}
   else for(int c=1;c<=3;c++)if(c!=a){q[j]=a^c;self(self,j-1,c,q,t);}
  }
 };
 walk(walk,5,rootHue,start,{});
 return out;
}
int main(int argc,char**argv){
 string mode=argv[1];
 if(mode=="risk"){
  Tags tags{};
  vector<pair<W,Tr>> raw[64];for(int m=0;m<64;m++){F k;for(int e=0;e<6;e++)k[e]=m>>e&1;raw[m]=paths(k,-1,1);}
  int threshold=atoi(argv[2]);
  while(cin>>tags[0]){
   for(int i=1;i<4;i++)cin>>tags[i];
   int z=4;for(int t=0;t<9;t++)if(find(tags.begin(),tags.begin()+4,t)==tags.begin()+4)tags[z++]=t;
   do{
    array<int8_t,2187> db;db.fill(-1);
    for(int pivot=1;pivot<=5;pivot++){
    int counts[128];
    for(int m=0;m<128;m++){
     int b=0,n=0;
     for(auto [q,tr]:raw[m&63]){
      int u=q[pivot];
      for(int h=1;h<=3;++h)if((u!=h)==bool(m>>6)){
       q[pivot]=h;
       int x=encode(q);if(db[x]<0)db[x]=rank_good(tags,q);b+=!db[x];++n;
      }
     }
     counts[m]=b*(65536/n);
    }
    vector<pair<int,int>> types;
    for(int m=0;m<128;m++)if(counts[m]>=threshold)for(int L=0;L<128;L++){
      if(!(m&64)&&!(L&64))continue;
      types.emplace_back(L,m&~L);
    }
    sort(types.begin(),types.end());types.erase(unique(types.begin(),types.end()),types.end());
    vector<int> flags;
    for(auto [L,R]:types){
     vector<int> bits;
     for(int e=0;e<7;e++)if(L>>e&1)bits.push_back(e);
     int d=bits.size(),n=1<<d,scale=1<<(2*d);
     int maxv=0;
     for(int x=0;x<n&&maxv<threshold*scale;x++){
      int sum=0;
      for(int y=0;y<n;y++){
       int v=R,w=1;
       for(int i=0;i<d;i++){
        int h=(x>>i&1)+1;
        if(y>>i&1){v|=1<<bits[i];w*=4-h;}else w*=h;
       }
       sum+=w*counts[v];
      }
      maxv=max(maxv,sum);
     }
     if(maxv<threshold*scale)continue;
     int s=0;for(int e=0;e<7;e++)s|=(L>>e&1?2:R>>e&1?1:0)<<(2*e);
     flags.push_back(s);
    }
    sort(flags.begin(),flags.end());
    for(int f:flags){for(int a:tags)cout<<a<<' ';cout<<pivot<<' '<<f<<'\n';}
    }
   }while(next_permutation(tags.begin()+4,tags.end()));
  }
  return 0;
 }
 int kind=atoi(argv[1]); bool parity=kind==2;
 ifstream in(parity?"COL.txt":"COL-full.txt");
 for(int d=0;d<2;d++)for(int k=0;k<3;k++){
  int z;in>>z;
  while(z--){
   Profile p{};int a;
   for(auto& x:p.hues){in>>a;x=a;}
   for(int j=0;j<(d==0?4:8);j++){in>>a;p.pins[j]=a;}
   ps[d][k].push_back(p);
  }
 }
 int op[16][16]={};
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int u=0;u<4;u++)for(int v=0;v<4;v++)
  if(a>>u&1 && b>>v&1)op[a][b]|=1<<(u^v);
 unsigned long long rows=0,pass=0;
 int code,id=0,pivot;
 Tags tags;
 while(cin>>tags[0]){
  for(int i=1;i<9;i++)cin>>tags[i];cin>>pivot>>code;
  F f;for(int i=0;i<6;i++)f[i]=code>>(2*i)&3;
  int special=code>>12;
  array<int8_t,2187> rank;rank.fill(-1);
  vector<Tr>T;
  for(int h=3;h>=1;h--)for(auto [q,tr]:paths(f,-1,h)){
    int k=q[pivot];
    for(int p=1;p<=3;p++)if(special==2||p!=k){
     q[pivot]=p;int x=encode(q);if(rank[x]<0)rank[x]=rank_good(tags,q);
     tr[6]=3*(k-1)+p-1;
     if(rank[x])T.push_back(tr);
    }
  }
  sort(T.begin(),T.end());T.erase(unique(T.begin(),T.end()),T.end());
  auto rec=[&](auto self,int d,array<Profile const*,7> S)->void{
    if(d>=0){
     auto& P=d==6?ps[1][special]:ps[0][f[d]];
     for(auto i=P.rbegin();i!=P.rend();++i){S[d]=&*i;self(self,d-1,S);}
     return;
    }
    ++rows;
    for(int mask=0;mask<32;mask++){
     int m=mask<<1,ell=popcount(unsigned(m&~(1<<pivot)));
     if(ell>=3)continue;
     int mid=2*(m>>pivot&1);
     const auto& C=S[6]->pins;
     int need=max((kind==1?2:3)-C[mid], (kind==0?2:3)-C[4+mid]);
     if(ell>=need)continue;
     for(int i=0;i<6;i++){ell+=S[i]->pins[2*(m>>i&1)+(m>>(i+1)&1)];if(ell>=need)break;}
     if(ell<need)return;
    }
    ++pass;
    int goal=parity?2:15^(1<<kind);
    for(auto& t:T){
     int Sx=1;
     for(int j=6;j>=0&&Sx;j--)Sx=op[Sx][S[j]->hues[t[j]]];
     if(Sx&goal)return;
    }
    cerr<<"HARD "<<id<<" at "<<pivot<<endl;exit(3);
  };
  rec(rec,6,{});
  ++id;
 }
 cout<<"FINAL "<<id<<' '<<rows<<' '<<pass<<" 0\n";
}
