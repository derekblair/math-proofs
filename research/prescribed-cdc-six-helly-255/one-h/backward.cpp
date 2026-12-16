#define ZERO_H_LIBRARY
#include "zero_h.cpp"
#include <set>
bool subsets(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
F overlap(F a,F b){for(int i=0;i<4;i++)a.b[i]&=b.b[i];return a;}
F trans(F f,int d){
 int h=d>>6,l=d&63;F g;
 for(int i=0;i<4;i++){
  U n=f.b[i];
  if(l&1)n=((n&0x5555555555555555ull)<<1)|((n>>1)&0x5555555555555555ull);
  if(l&2)n=((n&0x3333333333333333ull)<<2)|((n>>2)&0x3333333333333333ull);
  if(l&4)n=((n&0x0f0f0f0f0f0f0f0full)<<4)|((n>>4)&0x0f0f0f0f0f0f0f0full);
  if(l&8)n=((n&0x00ff00ff00ff00ffull)<<8)|((n>>8)&0x00ff00ff00ff00ffull);
  if(l&16)n=((n&0x0000ffff0000ffffull)<<16)|((n>>16)&0x0000ffff0000ffffull);
  if(l&32)n=(n<<32)|(n>>32);
  g.b[i^h]=n;
 }
 return g;
}
F allowed(Sl const&b,int mode){
 F m;
 for(int z=0;z<256;z++){
  int p=z>>4,v=z&15;
  int x=2*(popcount(unsigned(p))&1)+(1^(popcount(unsigned(v))&1)),c=0;
  for(int w=0;w<3;w++)c|=(2*(p>>w&1)+(v>>w&1))<<(2*w);
  if(x==1||x==2||(mode==1&&x==0)||(mode==2&&x==3))
   if(b.a[3^x]>>c&1)continue;
  m.set(z);
 }
 return overlap(m,tr(m,tau));
}
struct T {F f;int n;};
vector<T> twigs;
vector<vector<int>> rights;
bool checkPair(F x,F y) {return subsets(x,y);}
#ifndef BACKWARD_LIBRARY
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();initC();
 vector<F> canon_twig;
 vector<F> all;
 ifstream in(argv[1]);
 F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int r;in>>r;c.a[i]=r;}
  if(!rich(f))canon_twig.push_back(f);
 }
 sort(canon_twig.begin(),canon_twig.end(),[](F a,F b){auto s=a.size(),t=b.size();return s==t?a<b:s<t;});
 for(auto t:canon_twig){
  bool pass=true;
  for(auto const& r:twigs)if(subsets(r.f,t)){pass=false;break;}
  if(!pass)continue;
  unordered_set<F,Hash>labels;
  for(int p=0;p<120;p++){
   auto f=tr(t,pl[p]);if(!labels.insert(f).second)continue;
   twigs.push_back({f,f.size()});
   vector<int> r;each(f,[&](int z){r.push_back(rm[z]);});rights.push_back(move(r));
  }
 }
 cerr<<"minimal labelled thin stencils "<<twigs.size()<<endl;
 ifstream seeds(argv[2]);
 unordered_set<F,Hash> seed;
 unsigned h,l,mode;
 vector<F> X;
 unordered_map<F,F,Hash> key;
 auto add=[&](F f){
  if(!rich(f)||key.contains(f))return;
  F a=canon(f);
  for(int p=0;p<120;p++)key.emplace(tr(a,pl[p]),a);
  X.push_back(a);
 };
 while(seeds>>dec>>mode>>hex>>h>>l>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int r;seeds>>r;c.a[i]=r;}
  auto v=allowed(makeSl(f,1),mode);
  add(v);
 }
 cerr<<"initial target masks "<<X.size()<<endl;
 uint64_t tries=0;
 for(int i=0;i<X.size()&&i<50000;i++){
  F a=X[i];if(!hats(a))continue;
  for(auto const& R:rights){
   F r=full;bool use=true;
   for(int g:R){
    r=overlap(r,trans(a,g));
    if(r.size()<16){use=false;break;}
   }
   if(!use)continue;
   r=tr(r,lm);r=overlap(r,tr(r,tau));tries++;
   add(r);
  }
  if(i%100==0)cerr<<"processed "<<i<<" states "<<X.size()<<" tried "<<tries<<endl;
 }
 cerr<<"DONE "<<X.size()<<" tried "<<tries<<endl;
}

#endif
