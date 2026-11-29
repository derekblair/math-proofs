#define BK355_LIBRARY
#include "bkc355.cpp"
#include <random>
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();initC();initDemand();init355();
 ifstream o(argv[1]),s(argv[2]);
 vector<Raw> bars;
 F f;C c;
 while(o>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int r;o>>r;c.a[j]=r;}
  if(support(f)==31&&!hats(f))bars.push_back({f,c});
 }
 vector<pair<unsigned,SmallCut>> small;
 unsigned z,k,m;string str;
 while(s>>hex>>z>>k>>m>>str){
  SmallCut x{};for(int i=0;i<8;i++)x[i]=str[i]-'0';small.push_back({z,x});
 }
 mt19937_64 gen(355);size_t want[3]={24,24,24};
 for(int j=0;max({want[0],want[1],want[2]})&&j<2000000;j++){
  auto b=bars[gen()%bars.size()];int p=gen()%120;
  b.f=tr(b.f,pl[p]);b.c=cp(b.c,p);
  auto [fc,cc]=small[gen()%small.size()];
  if(ub(get(b.c,16))+cc[2]<4)continue;
  auto m=allowed355(makeSl(b.f,1),fc);bool isH=bool(hats(m));
  F common;each(b.f,[&](int u){common.set(wB[u]);});
  array<F,256> shift{};
  for(int i=0;i<256;i++)shift[i]=trans(common,i);
  bool fit=relative355(m,shift,fc);
  int code=!isH?0:fit?2:1;
  if(want[code]==0)continue;
  want[code]--;
  auto need=needed355(b.c,cc);
  cout<<hex<<fc<<" ";
  for(int t:cc)cout<<t;cout<<" ";
  for(auto w:b.f.b)cout<<w<<" ";for(auto w:b.c.a)cout<<unsigned(w)<<" ";
  for(auto w:m.b)cout<<w<<" ";for(auto w:need.a)cout<<unsigned(w)<<" ";
  cout<<dec<<isH<<" "<<fit<<"\n";
 }
 return max({want[0],want[1],want[2]})!=0;
}
