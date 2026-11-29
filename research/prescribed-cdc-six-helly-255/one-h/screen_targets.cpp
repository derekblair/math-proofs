#define BACKWARD_LIBRARY
#include "backward.cpp"
#include <bitset>
int L4[256],B4[256],xp[256],yp[256],pal6[6][1024];
void initFlat(){
 for(int z=0;z<256;z++){
  unsigned p=z>>4,v=z&15;
  for(int i=0;i<4;i++){
   int x=2*(p>>i&1)+(v>>i&1),y=x==1?2:x==2?1:x;
   L4[z]|=x<<(2*i);B4[z]|=y<<(2*i);
  }
  xp[z]=2*(popcount(p)&1)+(1^(popcount(v)&1));
  int y=xp[z];yp[z]=y==1?2:y==2?1:y;
 }
 array<int,3> p{1,2,3};
 int k=0;
 do{
  for(int i=0;i<1024;i++)
   for(int j=0;j<5;j++){
    int t=i>>(2*j)&3;
    if(t)pal6[k][i]|=p[t-1]<<(2*j);
   }
  k++;
 }while(next_permutation(p.begin(),p.end()));
}
bool good(F a,F b,int mode){
 bitset<1024> d;
 each(a,[&](int i){each(b,[&](int j){
  int base=L4[i]^B4[j]^(xp[i]<<8);
  d.set(base^256);d.set(base^512);
  if(mode==1)d.set(base);
  if(mode==2)d.set(base^768);
 });});
 bitset<1024> g;
 for(int i=0;i<1024;i++)if(d.test(i))
  for(int p=0;p<6;p++)g.set(pal6[p][i]);
 for(int i=0;i<5;i++)for(int j=i+1;j<6;j++){
  int shift=(1<<(2*i))|(j==5?0:1<<(2*j));
  for(int z=0;z<1024;z++)
   if(!(g.test(z)||g.test(z^shift)||g.test(z^(shift<<1))||g.test(z^(3*shift))))return false;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initFlat();
 ifstream in(argv[1]);ofstream out(argv[2]);
 F b;unsigned mode,H,L;string s;
 size_t n=0,k[3]{};
 while(in>>dec>>mode>>hex>>H>>L>>b.b[0]>>b.b[1]>>b.b[2]>>b.b[3]){
  getline(in,s);
  if(good(allowed(makeSl(b,1),mode),b,mode)){
   ++k[mode];out<<dec<<mode<<" "<<hex<<H<<" "<<L;for(auto x:b.b)out<<" "<<x;out<<s<<"\n";
  }
  n++;
 }
 cerr<<"relative filtered targets "<<n<<" survivors "<<k[0]<<"/"<<k[1]<<"/"<<k[2]<<endl;
}
