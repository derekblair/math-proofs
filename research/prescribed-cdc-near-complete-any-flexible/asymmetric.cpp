#define main saved
#include "report.cpp"
#undef main
// First requirement is on length-one leaf, second on true leaf.
// Numerator on denominator 2 for each deterministic local mode.
array<int,4> asym(int a,int b,int mode){
 array<int,4> w{};
 if(!(a|b)){w[0]=2;return w;}
 for(int s=1;s<4;s++)for(int o=1;o<4;o++)if(o!=s){
  int f=mode==0?s:o;
  if((!a||a==f)&&(!b||b==o))++w[s];
 }
 return w;
}
int main(){
 constexpr int p[]={0,2,1,3};
 for(int z=1;z<1024;z++){
  int d[6]={};for(int q=1;q<6;q++)d[q]=(z>>(2*(q-1)))&3;
  F f{};int j=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a||b!=1)f[j++]=p[d[a]^d[b]];
  duals.push_back(f);
 }
 for(int f=0;f<14;f++)for(int g=-1;g<14;g++)if(g==-1||(f==8&&g==13)||(f==9&&g==12)||(f==10&&g==11)){
  uint64_t mx=0;int pass=0,all=0;
  for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(i!=j&&i!=f&&i!=g&&j!=f&&j!=g){
   uint64_t good=UINT64_MAX;
   for(int col=1;col<=(g<0?1:3);col++){
    array<uint64_t,3>S{};
    for(auto&d:duals){
     if(d[f]&&d[f]!=1)continue;
     if(g>=0&&d[g]&&d[g]!=col)continue;
     int k=0,x=0,m=0;
     for(int r=0;r<14;r++)if(r!=i&&r!=j&&r!=f&&r!=g)if(int c=d[r])k++,x^=c,m|=1<<c;
     int aa=d[i],bb=d[j],K=k+(aa!=0)+(bb!=0),X=x^aa^bb,M=m|(aa?1<<aa:0)|(bb?1<<bb:0);
     uint64_t W[2]{};
     for(int mode=0;mode<2;mode++){
      auto wt=asym(aa,bb,mode);
      for(int c=0;c<4;c++)if(wt[c])W[mode]+=wt[c]*(basic(k+(c!=0),x^c,m|(c?1<<c:0))>>1);
      S[mode]+=W[mode];
     }
     S[2]+=min((W[0]+W[1])/2,basic(K,X,M));
    }
    good=min(good,*min_element(S.begin(),S.end()));
   }
   mx=max(mx,good);pass+=(good<Den);++all;
   if(g>=0&&good>=Den)cout<<"hard "<<f<<" "<<g<<" sister "<<i<<" "<<j<<" "<<good<<"\n";
  }
  cout<<f<<" "<<g<<" "<<pass<<"/"<<all<<" max "<<mx<<endl;
 }
}
