#define FG_RICH_LIBRARY
#include "FH-rich.cpp"
#include "RichTrie.h"
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();initGB();
 auto P=capMin4(load(4,argv[1]));if(P.size()!=201)return 3;
 RichTrie T(P);uint64_t seed=0x98fbf8ab632159deull,visited=0,found=0;
 auto next=[&](){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;};
 for(int n=0;n<4096;n++){
  std::array<F,64>A;
  for(int i=0;i<64;i++){
   int count=(n%4==0?next()%3:n%4==1?next()%8:next()%32);
   for(int j=0;j<count;j++)A[i].set(next()%256);
  }
  std::map<U,F>X,Y;
  T.run(A,[&](Part a,F f){if(!X.emplace(a.f,f).second)abort();},visited);
  for(auto a:P){
   F f;
   for(U s=a.f;s;s&=s-1)f.add(A[countr_zero(s)]);
   f.add(tr(f,tau));for(auto&x:f.b)x=~x;
   if(rich(f))Y.emplace(a.f,f);
  }
  if(X!=Y)return 4;found+=X.size();
 }
 cout<<"exact rich frontier trie cases "<<4096<<" profiles "<<P.size()<<" nodes "<<T.T.size()<<" visited "<<visited<<" kept "<<found<<endl;
}
