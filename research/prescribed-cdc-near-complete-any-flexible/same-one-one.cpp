#define main saved
#include "report.cpp"
#undef main
struct Summary{int k=0,x=0,m=0;void add(int a){if(a)k++,x^=a,m|=1<<a;}uint64_t cost(){return basic(k,x,m);}};
array<int,4> W(int k,int mode,int x,int y){
 array<int,4>a{};
 if(!x&&!y){a[0]=4;return a;}
 if(k==0){
  auto w=contraction(x,y);for(int i=0;i<4;i++)a[i]=2*w[i];return a;
 }
 for(int s=1;s<4;s++)for(int o=1;o<4;o++)if(o!=s)
  for(int p=0;p<2;p++)if(mode==2||mode==p){
   int q=p==0?s:o;
   if((!x||x==(k==1?q:o))&&(!y||y==(k==1?o:q)))a[s]+=mode==2?1:2;
  }
 return a;
}
int main(){
 constexpr int p[]={0,2,1,3};
 for(int z=1;z<1024;z++){
  int d[6]={};for(int q=1;q<6;q++)d[q]=(z>>(2*(q-1)))&3;
  F f{};int j=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a||b!=1)f[j++]=p[d[a]^d[b]];
  duals.push_back(f);
 }
 int residual=0,good=0,total=0;
 uint64_t worst=0;
 for(int f=0;f<14;f++)for(int g=f+1;g<14;g++){
  vector<F>A;
  for(auto&d:duals)if((!d[f]||d[f]==1)&&(!d[g]||d[g]==2))A.push_back(d);
  uint64_t direct=0;
  for(auto&d:A){Summary r;for(int i=0;i<14;i++)if(i!=f&&i!=g)r.add(d[i]);direct+=r.cost();}
  if(direct<Den)continue;
  cerr<<"hard initial "<<f<<" "<<g<<" "<<direct<<endl;
  ++residual;
  for(int a=0;a<14;a++)for(int b=a+1;b<14;b++)if(a!=f&&a!=g&&b!=f&&b!=g)
   for(int k=0;k<3;k++){
    uint64_t S[3]{};
    for(auto&d:A){
     Summary r;for(int i=0;i<14;i++)if(i!=f&&i!=g&&i!=a&&i!=b)r.add(d[i]);
     auto t=r;t.add(d[a]);t.add(d[b]);uint64_t u=t.cost();
     for(int m=0;m<(k==0?1:3);m++){
      uint64_t w=0;auto z=W(k,m,d[a],d[b]);
      for(int c=0;c<4;c++){auto t=r;t.add(c);w+=z[c]*(t.cost()>>2);}
      S[m]+=(k==0||m==2)?min(w,u):w;
     }
    }
    uint64_t ans=*min_element(S,S+(k==0?1:3));
    worst=max(worst,ans);++total;good+=(ans<Den);
    if(ans>=Den)cout<<"HARD "<<f<<" "<<g<<"; "<<a<<" "<<b<<" "<<k<<" "<<ans<<endl;
   }
 }
 cout<<"residual initial "<<residual<<"; classified "<<good<<"/"<<total<<" worst "<<worst<<" den "<<Den<<endl;
}
