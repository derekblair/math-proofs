#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using U=__uint128_t;
using I=__int128_t;
struct O {int pos[4],step[24],mixed[24],diff[10],sg[1024],w[1024];unsigned bm;};
int main(int argc,char**argv){
 int f,ns,no,ne; cin>>f;
 vector<U> V(1377810); FILE *fp=fopen("anchor-volume-fp.bin","rb");assert(fp&&fread(V.data(),16,V.size(),fp)==V.size());
 int rad[8]={9,9,9,9,2,3,5,7},d[8]={1};for(int i=1;i<8;i++)d[i]=d[i-1]*rad[i-1];
 for(int form=0;form<f;form++){
 cin>>ns>>no>>ne;vector<O> os(no);
 for(auto &o:os){for(int i=0,x;i<4;i++)cin>>x,o.pos[x]=i;
  o.bm=0;int k=0;
  for(int i=0,l,u;i<ns;i++){cin>>l>>u;if(l<0)o.step[i]=d[u];else if(u==4)o.step[i]=d[4+l];else{o.step[i]=d[u];o.bm|=1u<<i;o.mixed[i]=k;o.diff[k++]=d[l]-d[u];}}
  o.sg[0]=1;o.w[0]=0;
  for(int j=1;j<(1<<k);j++){int bit=countr_zero((unsigned)j);o.sg[j]=-o.sg[j&(j-1)];o.w[j]=o.w[j&(j-1)]+o.diff[bit];}
 }
 if(argc>1 && form!=atoi(argv[1]))continue;
 ofstream res("res"+to_string(form)+".txt");
 uint64_t cases=0,miss=0;unsigned M=1u<<ns;
 vector<vector<int>> lo(no,vector<int>(1<<(ns/2))),hi(no,vector<int>(1<<(ns-ns/2)));
 for(int z=0;z<no;z++){auto&o=os[z];for(unsigned i=1;i<lo[z].size();i++)lo[z][i]=lo[z][i&(i-1)]+o.step[countr_zero(i)];for(unsigned i=1;i<hi[z].size();i++)hi[z][i]=hi[z][i&(i-1)]+o.step[ns/2+countr_zero(i)];}
 for(unsigned x=0;x<M;x++){
  if(popcount(x)<11)continue;
  cases++;
  I weight[6]={}, error[6]={},sum=0, es=0;
  for(int z=0;z<no;z++){auto&o=os[z];int j=lo[z][x&((1<<(ns/2))-1)]+hi[z][x>>(ns/2)];
   unsigned sx=x&o.bm;int k=0;
   for(unsigned y=sx;y;y&=y-1)k|=1<<o.mixed[countr_zero(y)];
   I w=0;
   for(unsigned v=k;;v=(v-1)&k){int idx=j+o.w[v];assert(idx>=0&&idx<(int)V.size());w+=o.sg[v]*(I)V[idx];if(!v)break;}
   I e=1u<<popcount(sx);sum+=w;es+=e;
   for(int a=0,r=0;a<4;a++)for(int b=a+1;b<4;b++,r++)if(o.pos[a]<o.pos[b])weight[r]+=w,error[r]+=e;
  }
  bool ok=false;for(int r=0;r<6;r++)if(3*(weight[r]-error[r])>=sum+es&&3*(weight[r]+error[r])<=2*(sum-es)){ok=true;break;}
  if(!ok){miss++;res<<x<<"\n";}
 }
 cout<<form<<" "<<ns<<" "<<cases<<" "<<miss<<endl;
 }
}
