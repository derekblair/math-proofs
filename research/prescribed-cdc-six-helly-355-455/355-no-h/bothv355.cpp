#define ZERO_H_LIBRARY
#include "zero_h.cpp"
struct Cap3 { unsigned bits;array<int,8>c; };
vector<Cap3> small3[6];
unsigned minima[6], xgate[5],ygate[5], gates[5][5];
using Q=uint16_t;
int popSl(Sl const&s,int i){return popcount(s.a[i]);}
bool fastCut(C a,C b,Cap3 const&s){
 for(int m=1;m<32;m++){
  int x=m>>4,t=m>>3&1,u=x+4*t;
  bool pass=false;
  eachPair(masks[get(a,m)],[&](int p,int q){
   eachPair(masks[get(b,m&15)],[&](int e,int f){
    pass|=(p+e+s.c[u]>=4&&q+f+s.c[7^u]>=4);
   });
  });
  if(!pass)return false;
 }
 return true;
}
Q generous(array<int,4>const&a,array<int,4>const&b){
 Q u=0;
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(a[x]+b[y]>64)u|=1<<(x+4*y);
 return u;
}
Q actual(Sl const&a,Sl const&b){
 Q u=0;
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(a.a[x]&b.a[y])u|=1<<(x+4*y);
 return u;
}
unsigned gate(unsigned allow,Q found){
 for(unsigned r=allow;r;r&=r-1){
  int i=countr_zero(r);
  if(found&minima[i])allow^=1u<<i;
 }
 return allow;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();initC();
 ifstream cp3(argv[2]);
 unsigned f,which,m;string s;
 int nsc=0;
 while(cp3>>hex>>f>>which>>m>>s){
  if(popcount(f)!=4)continue;
  auto &p=small3[which].emplace_back();p.bits=f;
  for(int i=0;i<8;i++)p.c[i]=s[i]-'0';
  if(minima[which]&&minima[which]!=m)return 3;
  minima[which]=m;
  for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)
   if(a+p.c[1]>=4&&b+p.c[2]>=4)gates[a][b]|=1u<<which;
  nsc++;
 }
 cerr<<"exact small profiles/cuts "<<nsc<<endl;
 vector<int> fix;
 int push[5][5]{};
 for(int p=0;p<120;p++){
  int i=0,t=0;for(;pm[p][1<<i]!=16;i++){}
  for(;pm[p][1<<t]!=8;t++){}
  push[i][t]=p;
  if(i==4&&t==3)fix.push_back(p);
 }
 cerr<<"fixed perms "<<fix.size()<<endl;
 ifstream in(argv[1]);F u;C c;
 while(in>>hex>>u.b[0]>>u.b[1]>>u.b[2]>>u.b[3]){
  for(int i=0;i<16;i++){int r;in>>r;c.a[i]=r;}
  if(support(u)!=31||hats(u)||!cabs(u))continue;
  unordered_set<F,Hash> done;
  for(int i=0;i<5;i++)for(int t=0;t<5;t++)if(i!=t){
   int p=push[i][t], m=ub(get(c,1<<i));
   if(m<3)continue;
   auto a=tr(u,pl[p]);auto b=cp(c,p);
   unsigned V=cabs(a);bool avoid=false;
   for(unsigned z=V;z;z&=z-1)if(popcount(unsigned(countr_zero(z)))&1){avoid=true;break;}
   if(avoid)continue;
   if(done.contains(a))continue;
   Marked x{a,b,makeSl(a,0),{},{},{},m};
   for(int j:fix){
    auto g=tr(a,pl[j]);
    if(done.insert(g).second)x.v.push_back({g,cp(b,j),makeSl(g,1)});
   }
   for(int j=0;j<4;j++){
    x.szA[j]=popSl(x.a,j);x.szB[j]=popSl(x.v[0].b,j);
   }
   tabs.push_back(move(x));
  }
 }
 cerr<<"large shapes "<<tabs.size()<<endl;
 sort(tabs.begin(),tabs.end(),[](auto const&a,auto const&b){return a.f<b.f;});
 ofstream out(argv[3]);
 uint64_t pairs=0,sizes=0,variants=0,fails=0,tries=0,possible=0;
 for(int i=0;i<tabs.size();i++){
  auto const&A=tabs[i];
  for(int j=0;j<=i;j++){
   auto const&B=tabs[j];pairs++;
   unsigned gg=gates[A.maxcut][B.maxcut];if(!gg)continue;
   unsigned test=gate(gg,generous(A.szA,B.szB));if(!test)continue;
   sizes++;
   for(auto const& b:B.v){
    variants++;Q masks=actual(A.a,b.b);
    auto left=gate(test,masks);if(!left)continue;
    fails++;
    for(unsigned idx=left;idx;idx&=idx-1)for(auto const&d:small3[countr_zero(idx)]){
     if((masks&d.bits)||A.maxcut+d.c[1]<4||B.maxcut+d.c[2]<4)continue;
     tries++;
     if(!fastCut(A.c,b.cuts,d))continue;
     possible++;
     if(possible<=1000){
      for(auto w:A.f.b)out<<hex<<w<<" ";for(auto w:b.f.b)out<<w<<" ";
      for(auto w:A.c.a)out<<unsigned(w)<<" ";for(auto w:b.cuts.a)out<<unsigned(w)<<" ";
      out<<d.bits<<" ";for(int w:d.c)out<<w;
      out<<dec<<"\n";
     }
    }
   }
  }
  if(i%1000==0){
   cerr<<"index "<<i<<" pairs "<<pairs<<" permitted sizes "<<sizes<<" variants "<<variants<<" fails "<<fails<<" full c checks "<<tries<<" cutpossible "<<possible<<endl;
  }
 }
 cerr<<"DONE pairs "<<pairs<<" sizes "<<sizes<<" variants "<<variants<<" fails "<<fails<<" exact cut "<<tries<<" possible "<<possible<<endl;
}
