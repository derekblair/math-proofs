#include "helpers.cpp"
using Sig=array<uint32_t,3>;
Sig perm(Sig a,int p){
 Sig s{};
 for(int i=0;i<3;i++)for(unsigned m=a[i];m;m&=m-1)s[i]|=1u<<pm[p][countr_zero(m)];
 return s;
}
int place(int s,int om){int m=(1<<om)-1;return (s&m)|((s&~m)<<1);}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();
 vector<int> fix;for(int p=0;p<120;p++)if(pm[p][1]==1)fix.push_back(p);
 vector<Sig>L[2],R[2];
 Sig s;ifstream in(argv[1]);int h;
 while(in>>h>>hex>>s[0]>>s[1]>>s[2]>>dec){
  R[h].push_back(s);
  bool ok=true;for(int p:fix)if(perm(s,p)<s){ok=false;break;}
  if(ok)L[h].push_back(s);
 }
 uint32_t good[32]{};
 for(int a=2;a<32;a++)for(int b=2;b<32;b++){int x=place(a,0),y=place(b,1);if((x|y)==63&&(x&y))good[a]|=1u<<b;}
 for(int i=0;i<2;i++)for(int j=0;j<2;j++){
  uint64_t z[8]{},runs=0;
  for(auto a:L[i]){
   Sig u{};for(int k=0;k<3;k++)for(unsigned m=a[k];m;m&=m-1)u[k]|=good[countr_zero(m)];
   for(auto b:R[j]){
    int g=0;for(int k=0;k<3;k++)g|=bool(u[k]&b[k])<<k;
    ++z[g];++runs;
   }
  }
  cout<<"classes "<<i<<" "<<j<<" relabeled "<<runs<<" codes";
  for(auto k:z)cout<<" "<<k;cout<<endl;
 }
}
