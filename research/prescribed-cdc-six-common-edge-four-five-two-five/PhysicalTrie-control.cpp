#define FG_RICH_LIBRARY
#include "FH-rich.cpp"
#include <chrono>
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();initGB();init_cut_lookup();
 auto p2=load(2,argv[1]),p4=capMin4(load(4,argv[1]));
 if(p2.size()!=3||p4.size()!=201)return 3;
 RichTrie T(p4);vector<F> W;F f;C c;ifstream in(argv[2]);
 uint64_t count=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(auto &q:c.a){int r;if(!(in>>r)||r<1||r>=18)return 4;q=r;}
  if(support(f)==31&&!hats(f)&&count++%83==0)W.push_back(f);
 }
 uint64_t work=0,kept=0,tasks=0;double fast=0,slow=0,fair=0;
 using C=std::chrono::steady_clock;
 for(int sh:shape)for(int side:{0,1}){
  auto M=initMatch(sh%64,sh/64);
  for(auto f:W){
   auto A=atomsFG(f,M,side);
   for(auto u:p2){
    array<F,64> mapped{};
    for(U p=u.f;p;p&=p-1)for(int i=0;i<64;i++)mapped[i].add(A[countr_zero(p)][i]);
    vector<pair<U,F>> x,y,z;
    auto a=C::now();
    T.runClosed(mapped,[&](Part const&p,F const&m){x.emplace_back(p.f,m);},work);
    auto b=C::now();
    for(auto const&p:p4){
     F m=maskFG(A,u,p);if(rich(m))y.emplace_back(p.f,m);
    }
    auto c=C::now();
    for(auto const&p:p4){
     F m;
     for(U f=p.f;f;f&=f-1)m.add(mapped[countr_zero(f)]);
     for(U &w:m.b)w=~w;
     if(rich(m))z.emplace_back(p.f,m);
    }
    auto d=C::now();
    fair+=std::chrono::duration<double>(d-c).count();
    fast+=std::chrono::duration<double>(b-a).count();
    slow+=std::chrono::duration<double>(c-b).count();
    sort(x.begin(),x.end());sort(y.begin(),y.end());sort(z.begin(),z.end());
    if(x!=y||x!=z)return 5;
    kept+=x.size();++tasks;
   }
  }
 }
 cout<<"independent physical-prefix diff tasks "<<tasks<<" all naive profiles "<<tasks*p4.size()<<" visited nodes "<<work<<" kept "<<kept<<endl;
 cerr<<"illustrative trie "<<fast<<" sec vs naive "<<slow<<" sec vs preclosed "<<fair<<" sec (not end-to-end)\n";
}
