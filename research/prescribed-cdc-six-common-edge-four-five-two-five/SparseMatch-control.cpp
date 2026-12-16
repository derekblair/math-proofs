#define FG_RICH_LIBRARY
#include "FH-rich.cpp"
#include "SparseMatch.h"
#include <chrono>
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();initGB();init_cut_lookup();
 vector<F> W;F f;C c;ifstream in(argv[1]);
 uint64_t count=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(auto &q:c.a){int r;if(!(in>>r)||r<1||r>=18)return 4;q=r;}
  if(support(f)==31&&!hats(f)&&count++%83==0)W.push_back(f);
 }
 uint64_t tasks=0,closed=0;double sparse=0,dense=0;
 using C=std::chrono::steady_clock;
 for(int sh:shape){
  auto M=initMatch(sh%64,sh/64);SparseMatch S(M);
  for(int side:{0,1})for(auto f:W){
   auto a=C::now();
   Atom v=S.atoms(f,side);
   auto b=C::now();
   Atom w=atomsFG(f,M,side);
   auto c=C::now();
   sparse+=std::chrono::duration<double>(b-a).count();
   dense+=std::chrono::duration<double>(c-b).count();
   if(v!=w)return 5;++tasks;
   for(auto &r:v)for(F u:r)closed+=u.size();
  }
 }
 cout<<"exact sparse physical adjacency vs dense "<<tasks<<" complete atoms tables "<<closed<<" total literal loads\n";
 cerr<<"illustrative sparse "<<sparse<<" sec vs dense "<<dense<<" sec; excludes input indexing and end-to-end cost\n";
}
