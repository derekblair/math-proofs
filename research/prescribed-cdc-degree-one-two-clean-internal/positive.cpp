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
using Mem=array<int,6>;using Flag=array<int,6>;using Trial=array<uint8_t,6>;
struct State{array<uint8_t,9> R;array<uint8_t,8>C;};
vector<State> B[2][3];
int main(int argc,char**argv){
 int RARE=atoi(argv[1]);
 ifstream ff("CAT-full.txt");
 for(int d=0;d<2;d++)for(int t=0;t<3;t++){
  int z;ff>>z;B[d][t].resize(z);
  for(State& s:B[d][t]){
   int a;for(auto& x:s.R){ff>>a;x=a;}
   for(int i=0;i<(d?8:4);i++){ff>>a;s.C[i]=a;}
  }
 }
 C tag{};int K,J=0;unsigned long long cases=0,rob=0,bad=0;
 while(cin>>tag[0]){
  for(int i=1;i<9;i++)cin>>tag[i];cin>>K;
  ++J;
  Flag f;for(int i=0;i<6;i++)f[i]=K>>(2*i)&3;
  for(int at=0;at<6;at++)if(f[at]){
   vector<Trial>P;
   array<int,2187> cache;cache.fill(-1);
   auto run=[&](auto self,int d,int p,R q,Trial T)->void{
    for(int h=1;h<=3;h++)if(d==at||f[d]==2||(p!=h)==bool(f[d])){
     T[d]=3*(p-1)+h-1;
     if(d==5){
      q[6]=h;int key=encode(q);if(cache[key]<0)cache[key]=good(q,tag);
      if(cache[key])P.push_back(T);
     }else for(int z=1;z<=3;z++)if(z!=h){q[d+1]=h^z;self(self,d+1,z,q,T);}
    }
   };
   for(int q=1;q<=3;q++)run(run,0,q,R{q},{});
   auto cut=[&](array<State const*,6>const&C){
    int L[2]={0,5},R[2]={0,5};
    for(int i=0;i<at;i++){
     auto c=C[i]->C;int a=min(L[0]+c[0],L[1]+c[2]),b=min(L[0]+c[1],L[1]+c[3])+1;L[0]=a;L[1]=b;
    }
    for(int i=5;i>at;i--){
     auto c=C[i]->C;int a=min(R[0]+c[0],R[1]+c[1]),b=min(R[0]+c[2],R[1]+c[3])+1;R[0]=a;R[1]=b;
    }
    auto c=C[at]->C;
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)
     if(L[i]+R[j]+c[2*i+j]<(RARE?2:3)||L[i]+R[j]+c[4+2*i+j]<(RARE?3:2))return false;
    return true;
   };
   auto submit=[&](auto self,int d,array<State const*,6>& C,Mem M)->void{
    if(d<6){
     int t=0;for(auto& s:B[d==at][f[d]]){C[d]=&s;M[d]=t++;self(self,d+1,C,M);}return;
    }
    ++cases;
    if(!cut(C))return;
    ++rob;
    for(auto w:P){
     int p=1;
     for(int i=0;i<6;i++){
      int z=C[i]->R[w[i]],x=0;
      for(int u=0;u<4;++u)if(p>>u&1)for(int v=0;v<4;++v)if(z>>v&1)x|=1<<(u^v);
      p=x;
      if(!p)break;
     }
     if(p&~(1<<RARE))return;
    }
    ++bad;
    cout<<"HARD "<<J<<" AT "<<at<<" OPTIONS";
    for(int a:M)cout<<' '<<a;
    cout<<" TAGS";for(int a:tag)cout<<' '<<a;
    cout<<" FLAGS "<<K<<endl;
    if(bad>=12)exit(3);
   };
   array<State const*,6> Q;submit(submit,0,Q,{});
  }
  if(J%100==0)cerr<<J<<" "<<cases<<" "<<rob<<" "<<bad<<'\n';
 }
 cerr<<"FINAL "<<J<<" "<<cases<<" "<<rob<<" "<<bad<<'\n';
}
