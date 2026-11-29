#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using A=array<int,12>;
int bc(int x){return __builtin_popcount((unsigned)x);}
int main(int argc,char**argv){const int select=argc>1?atoi(argv[1]):16;
 int cap[5][6]{};for(int d=2;d<=4;d++)for(int i=0;i<6;i++)cin>>cap[d][i];
 int N,M,ci,si,n;cin>>N>>M;
 vector<pair<int,A>>charts;
 vector<pair<int,vector<pair<int,int>>>>shapes;
 for(int z=0;z<N;z++){A a={};cin>>ci;for(int i=0;i<9;i++)cin>>a[i];charts.push_back({ci,a});}
 for(int z=0;z<M;z++){cin>>si>>n;vector<pair<int,int>>s(n);for(auto &[x,y]:s)cin>>x>>y;shapes.push_back({si,s});}
 for(auto [id,s]:shapes){
  array<long long,5> total{};
  for(auto [ix,C]:charts){if(ix!=select) continue;
   A Dclose{},cd{};
   for(int u=0;u<9;u++){
    cd[u]=bc(C[u]);
    Dclose[u]=C[u]|(1<<u);
    for(int j=0;j<9;j++)if(C[u]>>j&1)Dclose[u]|=C[j];
   }
   A p; iota(p.begin(),p.end(),0);
   array<long long,5> counts{};
   do{
    A D={};bool okay=true;
    for(auto [i,j]:s){
     const int a=p[i],b=p[j];
     if(C[a]>>b&1){okay=false;break;}
     D[a]|=1<<b;D[b]|=1<<a;
    }
    if(!okay)continue;
    vector<int> U;
    A sep={};
    for(int u=0;u<9;u++)if(bc(D[u])==3){
     U.push_back(u);sep[u]=4095&~(Dclose[u]|D[u]);
     // Any degree outside the marked-eight atlas is rejected below.
    }
    counts[0]++;
    bool impossible=false;int high=0,def=0;
    for(int u=0;u<9;u++)if(bc(D[u])!=3)def|=1<<u;
    for(int u:U){
     int d=cd[u], f=bc(sep[u]);
     if(d<2||d>4){impossible=true;break;}
     int maxf=*max_element(cap[d],cap[d]+6);
     if(f>maxf){impossible=true;break;}
     if((d==3&&f>=2)||(d==4&&f>=1)){
      if(high&~C[u])impossible=true;
      high|=1<<u;
     }
    }
    if(impossible){counts[1]++;continue;}
    bool permit=false;
    for(int q=0;q<4096;q++){
     if(bc(q)!=4||(q&high)!=high)continue;
     if((q&~511)==0 && (q&def)==0){
      bool independent=true;
      for(int u=0;u<9;u++) if(q>>u&1 && (q&C[u])) independent=false;
      if(independent)continue;
     }
     bool good=true;
     for(int u:U){
      int d=cd[u];
      int k=(q>>u&1)?bc(q&C[u])+1:0;
      if(bc(sep[u])>cap[d][k]){good=false;break;}
      if(high>>u&1){
       int mask=bc(q&C[u]), miss=bc(q&sep[u]);
       if(!(mask==2&&miss==1) && !(d==3&&mask==1&&miss==2)){good=false;break;}
      }
     }
     if(good){permit=true;break;}
    }
    if(!permit){counts[2]++;continue;}
    if(bc(high)==2){
     bool pay=true;
     for(int u:U)if(high>>u&1)if(bc(C[u]&def)>1)pay=false;
     if(pay){counts[3]++;continue;}
    }
    counts[4]++; cout<<"R "<<id<<' '<<ix<<' '<<0; for(int a:D)cout<<' '<<a;cout<<'\n';
   }while(next_permutation(p.begin(),p.begin()+9));
   for(int i=0;i<5;i++)total[i]+=counts[i];
   cout<<id<<' '<<ix;for(auto c:counts)cout<<' '<<c;cout<<'\n';
  }
  cout<<id<<" ALL";for(auto c:total)cout<<' '<<c;cout<<'\n';
 }
}
