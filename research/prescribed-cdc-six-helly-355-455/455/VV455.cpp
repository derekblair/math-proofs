#define ZERO_H_LIBRARY
#include "zero_h.cpp"
struct Small4{U f;array<uint8_t,16>c;};
vector<Small4> small4;
U xt(U b,int t){
 if(t&1)b=((b&0x0000ffff0000ffffull)<<16)|((b>>16)&0x0000ffff0000ffffull);
 if(t&2)b=(b<<32)|(b>>32);
 return b;
}
U force(array<int,4>const&a,array<int,4>const&b){
 U base=0;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(a[i]+b[j]>64)base|=1ull<<(i+4*j);
 return base|(base<<16)|(base<<32)|(base<<48);
}
U x8(Sl const&a,Sl const&b){
 U r=0;
 for(int y=0;y<4;y++)for(int t=0;t<4;t++){
  U z=xt(b.a[y],t);
  for(int x=0;x<4;x++)if(a.a[x]&z)r|=1ull<<(x+4*y+16*t);
 }return r;
}
bool cuts(C a,C b,Small4 const&sm){
 for(int m=1;m<32;m++){
  int k=(m>>4)|(m&12);
  bool good=false;
  eachPair(masks[get(a,m)],[&](int r,int s){eachPair(masks[get(b,m&15)],[&](int p,int q){
   good|=r+p+sm.c[k]>=4 && s+q+sm.c[15^k]>=4;
  });});
  if(!good)return false;
 }return true;
}
#ifndef VV455_LIBRARY
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();
 ifstream S(argv[2]);U f;string b;
 while(S>>hex>>f>>b){
  Small4 s{f,{}};
  for(int i=0;i<16;i++)s.c[i]=b[i]-'0';
  if(s.c[1]!=1||s.c[2]!=1)return 3;
  small4.push_back(s);
 }
 if(small4.size()!=9)return 4;
 int push[5][5][5]{};vector<int> fix;
 for(int p=0;p<120;p++){
  int y=0,t=0,u=0;
  for(;pm[p][1<<y]!=16;y++){}
  for(;pm[p][1<<t]!=4;t++){}
  for(;pm[p][1<<u]!=8;u++){}
  push[y][t][u]=p;
  if(y==4&&((t==2&&u==3)||(t==3&&u==2)))fix.push_back(p);
 }
 ifstream in(argv[1]);F r;C c;
 while(in>>hex>>r.b[0]>>r.b[1]>>r.b[2]>>r.b[3]){
  for(int i=0;i<16;i++){int z;in>>z;c.a[i]=z;}
  if(support(r)!=31||hats(r)||!cabs(r))continue;
  unordered_set<F,Hash> seen;
  for(int y=0;y<5;y++)for(int t=0;t<5;t++)for(int u=t+1;u<5;u++)if(y!=t&&y!=u){
   int p=push[y][t][u],c1=ub(get(c,1<<y));if(c1<3)continue;
   auto a=tr(r,pl[p]);if(seen.contains(a))continue;
   bool reject=false;unsigned V=cabs(a);
   for(;V;V&=V-1)if(popcount(unsigned(countr_zero(V)))&1)reject=true;
   if(reject)continue;
   C b=cp(c,p);Marked z{a,b,makeSl(a,0),{},{},{},c1};
   for(int j:fix){
    F g=tr(a,pl[j]);
    if(seen.insert(g).second)z.v.push_back({g,cp(b,j),makeSl(g,1)});
   }
   for(int i=0;i<4;i++){
    z.szA[i]=popcount(z.a.a[i]);z.szB[i]=popcount(z.v[0].b.a[i]);
   }
   tabs.push_back(move(z));
  }
 }
 cerr<<"VV paired shapes "<<tabs.size()<<" small "<<small4.size()<<" relative perms "<<fix.size()<<endl;
 size_t pairs=0,test=0,variants=0,colors=0,possible=0;
 ofstream out(argv[3]);
 for(int i=0;i<tabs.size();i++){
  auto const&A=tabs[i];
  for(int j=0;j<=i;j++){
   auto const&B=tabs[j];pairs++;
   U g=force(A.szA,B.szB);
   if(all_of(small4.begin(),small4.end(),[&](auto const&s){return s.f&g;}))continue;
   test++;
   for(auto const&b:B.v){
    variants++;U x=x8(A.a,b.b);
    for(auto const&sm:small4)if(!(sm.f&x)){
     colors++;
     if(cuts(A.c,b.cuts,sm)){
      possible++;
      if(possible<=1000){
       out<<hex;
       for(U w:A.f.b)out<<w<<" ";for(U w:b.f.b)out<<w<<" ";out<<sm.f<<endl;
      }
     }
    }
   }
  }
 }
 cerr<<"END pairs "<<pairs<<" sizepossible "<<test<<" actual "<<variants<<" color fails "<<colors<<" cutpossible "<<possible<<endl;
}

#endif
