#include <cstdint>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using R=array<int,7>;using C=array<int,9>;
int full(C const& h){int k=0,m=0;int piv[8]={};for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)if(i!=0||j!=1){
 int a=((h[k]<<(2*i))^(h[k]<<(2*j)))&255;k++;
 for(int b=7;b>=0;--b) if(a>>b&1){if(piv[b])a^=piv[b];else{piv[b]=a;++m;break;}}
 }return m==8;}
bool good(R q,C tag){
 C h{};
 for(int i=0;i<5;++i)h[tag[4+i]]=q[i+1];
 int x=q[0],y=q[6];
 for(int a=1;a<=3;++a)if(a!=x)for(int b=1;b<=3;++b)if(b!=y){
  h[tag[0]]=a;h[tag[1]]=a^x;h[tag[2]]=b;h[tag[3]]=b^y;
  if(full(h))return true;
 }
 return false;
}
int encode(R q){int z=0;for(int x:q)z=z*3+x-1;return z;}
vector<R> hues[64];
void walks(int mask,int d,int h,R q){
 if(d==6){q[6]=h;hues[mask].push_back(q);return;}
 for(int a=1;a<=3;++a)if((a!=h)==bool(mask>>d&1)){
  if(d==5){walks(mask,d+1,a,q);}
  else for(int r=1;r<=3;++r)if(r!=a){
    q[d+1]=a^r;walks(mask,d+1,r,q);
  }
 }
}
#include <fstream>
using Trial=array<uint8_t,7>;using M=array<int,7>;
struct State{array<uint8_t,9>R;array<uint8_t,8>C;};
vector<State>B[2][3];
int main(int argc,char**argv){
 int mode=atoi(argv[1]); bool small=mode==2;
 ifstream ff(small?"COL.txt":"COL-full.txt");
 for(int d=0;d<2;d++)for(int t=0;t<3;t++){
  int z;ff>>z;B[d][t].resize(z);
  for(State& s:B[d][t]){
   int a;for(auto& x:s.R){ff>>a;x=a;}
   for(int i=0;i<(d?8:4);i++){ff>>a;s.C[i]=a;}
  }
 }
 int op[16][16]={};
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int u=0;u<4;u++)for(int v=0;v<4;v++)
 if((a>>u&1)&&(b>>v&1))op[a][b]|=1<<(u^v);
 C tag{};int K,J=0,fork;unsigned long long cases=0,rob=0;
 while(cin>>tag[0]){
  for(int i=1;i<9;i++)cin>>tag[i];cin>>fork>>K;++J;
  M f;for(int i=0;i<7;i++)f[i]=K>>(2*i)&3;
  vector<Trial>P;
  array<int8_t,2187> db;db.fill(-1);
  auto run=[&](auto self,int d,int p,R q,Trial T)->void{
   for(int h=1;h<=3;h++)if(f[d]==2||(p!=h)==bool(f[d])){
    T[d]=3*(p-1)+h-1;
    if(d==5){
     q[6]=h;int at=q[fork];int out=0;
     for(int v=1;v<=3;v++){
      if(f[6]==1&&v==at)continue;
      q[fork]=v;
      int key=encode(q);if(db[key]<0)db[key]=good(q,tag);
      if(db[key]){T[6]=3*(at-1)+v-1;P.push_back(T);}
     }
    }else for(int z=1;z<=3;z++)if(z!=h){q[d+1]=h^z;self(self,d+1,z,q,T);}
   }
  };
  for(int q=1;q<=3;q++)run(run,0,q,R{q},{});
  // Per-edge acceptance checks, with zero shafts omitted.
  vector<int> tested{6};for(int d=0;d<6;d++)if(f[d])tested.push_back(d);
  auto cut=[&](array<State const*,7> const&S){
   int L0=0,L1=5;
   auto cost=S[6]->C;
   for(int i=0;i<6;i++){
    auto c=S[i]->C;int a=min(L0+c[0],L1+c[2]),b=min(L0+c[1],L1+c[3]);
    if(i+1<6 && i+1!=fork)++b;
    if(i+1==fork){
     a+=min(cost[0]+(mode==1),cost[4]+(mode==0));
     b+=min(cost[2]+(mode==1),cost[6]+(mode==0));
    }
    L0=a;L1=b;
   }
   return L0>=3;
  };
  auto submit=[&](auto self,int d,array<State const*,7>&S,M indexes)->void{
   if(d<7){
    int k=0;for(auto&s:B[d==6][f[d]]){S[d]=&s;indexes[d]=k++;self(self,d+1,S,indexes);}return;
   }
   ++cases;if(!cut(S))return;++rob;
   int goal=small?2:15^(1<<mode);
   for(auto t:P){
    int p=1;
    for(int i:tested){p=op[p][S[i]->R[t[i]]];if(!p)break;}
    if(p&goal)return;
   }
   cout<<"HARD "<<J<<" FORK "<<fork<<" OPTIONS";
   for(int z:indexes)cout<<' '<<z;
   cout<<" TAGS";for(int z:tag)cout<<' '<<z;
   cout<<" FLAGS "<<K<<endl;exit(3);
  };
  array<State const*,7>S;submit(submit,0,S,{});
  if(J%500==0)cerr<<J<<" "<<cases<<" "<<rob<<'\n';
 }
 cerr<<"FINAL "<<J<<' '<<cases<<' '<<rob<<" 0\n";
}
