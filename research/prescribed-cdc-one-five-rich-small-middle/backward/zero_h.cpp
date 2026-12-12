#define main screen_original_main
#include "../screen.cpp"
#undef main
#include <unordered_set>
#include <iomanip>

struct Sl { array<U,4>a{}; };
Sl makeSl(F f,int pal) {
 Sl h;
 auto col=[&](int j){return pal? (j==1?2:j==2?1:j):j;};
 each(f,[&](int z){
  int p=z>>4,v=z&15;
  p|=(popcount(unsigned(p))&1)<<4;v|=(1^(popcount(unsigned(v))&1))<<4;
  int t=col(((p>>4)&1)*2+(v>>4)), rest=0;
  for(int j=0;j<3;j++)rest|=col(((p>>j)&1)*2+(v>>j&1))<<(2*j);
  h.a[t]|=U(1)<<rest;
 });
 return h;
}
int get(C a,int m){return m<16?a.a[m]:swapped[a.a[31^m]];}
int ub(int j){int m=0;eachPair(masks[j],[&](int a,int){m=max(m,a);});return m;}
int pairOK[2][2][18][18];
void buildOK(){
 for(int q=0;q<2;q++)for(int v=0;v<2;v++)for(int i=0;i<18;i++)for(int j=0;j<18;j++){
  int t=v?(1+q):0,u=1;
  eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){
   pairOK[q][v][i][j]|=a+c+t>=4 && b+d+u>=4;
  });});
 }
}
bool robust255(C a,C b,int mode){
 for(int m=1;m<32;m++)
  if(!pairOK[mode][m>>4][get(a,m)][get(b,m&15)])return false;
 return true;
}
struct Var{F f;C cuts;Sl b;};
struct Marked{
 F f;C c;Sl a;vector<Var>v;
 array<int,4> szA,szB;
 int maxcut;
};
vector<Marked> tabs;
#ifndef ZERO_H_LIBRARY
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();initC();buildOK();
 vector<int> fix;
 array<int,5> push{};
 for(int p=0;p<120;p++)for(int a=0;a<5;a++)if(pm[p][1<<a]==16){
  if(a==4)fix.push_back(p);
  push[a]=p;
 }
 cerr<<"fixed permutations "<<fix.size()<<endl;
 ifstream in(argv[1]);
 F f;C c;
 size_t unique=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int r;in>>r;c.a[m]=r;}
  if(support(f)!=31||hats(f))continue;
  unordered_set<F,Hash> done;
  for(int i=0;i<5;i++){
   int p=push[i], m=ub(get(c,1<<i));if(m<2)continue;
   F a=tr(f,pl[p]);C b=cp(c,p);
   if(done.contains(a))continue;
   Marked x{a,b,makeSl(a,0),{},{},{},m};
   for(int j:fix){
    F g=tr(a,pl[j]);
    if(done.insert(g).second)x.v.push_back({g,cp(b,j),makeSl(g,1)});
   }
   for(int j=0;j<4;j++){
    x.szA[j]=popcount(x.a.a[j]);
    x.szB[j]=popcount(x.v[0].b.a[j]);
   }
   tabs.push_back(move(x));
  }
  unique++;
 }
 cerr<<"catalogue "<<unique<<" fixed-label "<<tabs.size()<<endl;
 vector<int> high;
 for(int i=0;i<tabs.size();i++)if(tabs[i].maxcut>=3)high.push_back(i);
 cerr<<"high-cut shapes "<<high.size()<<endl;
 ofstream out(argv[2]);
 for(int mode=0;mode<2;mode++){
  size_t pairs=0,gate=0,variants=0,bad=0,feasible=0;
  for(int i=0;i<tabs.size();i++){
   auto const& A=tabs[i];if(!mode&&A.maxcut<3)continue;
   for(int j:high){
    auto const&B=tabs[j];if(!mode&&j>i)break;
    pairs++;
    bool tooLarge=false;
    for(int k=mode?0:1;k<=2;k++)if(A.szA[k]+B.szB[3^k]>64)tooLarge=true;
    if(tooLarge)continue;
    gate++;
    for(auto const& v:B.v){
     variants++;
     if((A.a.a[1]&v.b.a[2])||(A.a.a[2]&v.b.a[1])||(mode&&(A.a.a[0]&v.b.a[3])))continue;
     bad++;
     if(!robust255(A.c,v.cuts,mode))continue;
     feasible++;
     if(feasible<=1000) {
      out<<hex;for(auto w:A.f.b)out<<w<<" ";for(auto w:v.f.b)out<<w<<" ";
      for(auto w:A.c.a)out<<unsigned(w)<<" ";for(auto w:v.cuts.a)out<<unsigned(w)<<" ";
      out<<dec<<mode<<"\n";
     }
    }
   }
   if(i%1000==0)cerr<<"mode "<<mode<<" i "<<i<<" pairs "<<pairs<<" sizepossible "<<gate<<" variants "<<variants<<" disj "<<bad<<" cutpossible "<<feasible<<endl;
  }
  cerr<<"END mode "<<mode<<" pairs "<<pairs<<" sizepossible "<<gate<<" variants "<<variants<<" disj "<<bad<<" cutpossible "<<feasible<<endl;
 }
}
#endif
