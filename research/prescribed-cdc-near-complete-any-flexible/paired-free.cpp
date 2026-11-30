#define main saved
#include "report.cpp"
#undef main
int main(){
 constexpr int p[]={0,2,1,3};
 for(int z=1;z<1024;z++){
  int d[6]={};for(int q=1;q<6;q++)d[q]=(z>>(2*(q-1)))&3;
  F f{};int j=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a||b!=1)f[j++]=p[d[a]^d[b]];
  duals.push_back(f);
 }
 // Inverse image lists for the eight maps from parent hue to ANY other hue.
 vector<int> pre[8][4];
 for(int u=0;u<8;u++){
  pre[u][0].push_back(0);
  for(int s=1;s<=3;s++){
   vector<int> q;
   for(int c=1;c<=3;c++)if(c!=s)q.push_back(c);
   pre[u][q[(u>>(s-1))&1]].push_back(s);
  }
 }
 for(auto S:{pair{8,13},pair{9,12},pair{10,11}}){
  auto[f,g]=S;
  int pass=0,all=0;uint64_t worst=0;
  for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(i!=j&&i!=f&&i!=g&&j!=f&&j!=g){
   uint64_t best=UINT64_MAX;
   for(int cfix=1;cfix<=3;cfix++){
    array<array<uint64_t,8>,8>P{};
    for(auto&d:duals){
     if(d[f]&&d[f]!=1)continue;
     if(d[g]&&d[g]!=cfix)continue;
     int k=0,x=0,m=0;
     for(int r=0;r<14;r++)if(r!=f&&r!=g&&r!=i&&r!=j)if(int c=d[r])k++,x^=c,m|=1<<c;
     uint64_t Z[4][4];
     for(int a=0;a<4;a++)for(int b=0;b<4;b++)
      Z[a][b]=basic(k+(a!=0)+(b!=0),x^a^b,m|(a?1<<a:0)|(b?1<<b:0));
     for(int u=0;u<8;u++)for(int v=0;v<8;v++)
      for(int a:pre[u][d[i]])for(int b:pre[v][d[j]])P[u][v]+=Z[a][b];
    }
    for(auto&u:P)for(auto a:u)best=min(best,a);
   }
   worst=max(worst,best);pass+=(best<Den);++all;
   if(best>=Den)cout<<"HARD "<<f<<" "<<g<<" "<<i<<" "<<j<<" "<<best<<"\n";
  }
  cout<<f<<" "<<g<<" "<<pass<<"/"<<all<<" max "<<worst<<endl;
 }
}
