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
    for(int v=0;v<12;v++)if(v>=9||bc(D[v])!=3){
     ++counts[0];
     bool impossible=false,base=false,newcut=false;
     int safe=0;
     for(int u:U){
      int d=cd[u]; if(d<2||d>4){impossible=true;continue;} int cap=d==2?3:(d==3?2:0);
      int nobase=d==3?1:cap;
      int seen=sep[u]>>v&1;
      int f=bc(sep[u])-seen;
      impossible |= f>cap;
      base |= f>nobase;
      if(seen&&f==nobase){
       if(safe &~C[u])newcut=true;
       safe |= 1<<u;
      }
     }
     if(impossible)++counts[1];
     else if(base)++counts[2];
     else if(newcut)++counts[3];
     else {++counts[4]; cout<<"R "<<id<<' '<<ix<<' '<<v; for(int a:D)cout<<' '<<a;cout<<'\n';}
    }
   }while(next_permutation(p.begin(),p.begin()+9));
   for(int i=0;i<5;i++)total[i]+=counts[i];
   cout<<id<<' '<<ix;for(auto c:counts)cout<<' '<<c;cout<<'\n';
  }
  cout<<id<<" ALL";for(auto c:total)cout<<' '<<c;cout<<'\n';
 }
}
