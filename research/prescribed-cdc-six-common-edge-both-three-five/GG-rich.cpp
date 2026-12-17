#define FG_TERMINAL_ONLY
#include "GG-thin-front.cpp"
#include "OrbitCaps.h"
C demandAt(End const& R,Part const&u,int ss,int omit){
 C d;
 for(int m=0;m<16;m++){
  int low=(1<<omit)-1,x=(m&low)|((m&~low)<<1),y=x|(1<<omit);
  d.a[m]=cutLookup[cutIndex(m?R.c[x]:18,R.c[y],u.c[insert(ss,x)],u.c[insert(ss,y)])];
 }
 return d;
}
using Atom=array<array<F,16>,16>;
Atom atomsFG(F const& known,Match const& M,int side){
 Atom A{};
 if(!side)each(known,[&](int q){for(int t=0;t<16;t++)for(int r=0;r<16;r++)for(int p:M[t][r][q])if(p>=0)A[t][r].set(p);});
 else for(int t=0;t<16;t++)for(int r=0;r<16;r++)for(int q=0;q<256;q++)
  for(int p:M[t][r][q])if(p>=0&&known.has(p)){A[t][r].set(q);break;}
 return A;
}
F maskFG(Atom const&A,Part a,Part b){
 F used;
 for(U t=a.f;t;t&=t-1)for(U r=b.f;r;r&=r-1)used.add(A[countr_zero(t)][countr_zero(r)]);
 F m=tr(used,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|used.b[j]);
 return m;
}
C targetFG(C const&c,Part a,Part b,int s,int om,int side){
 End R;
 for(int i=1;i<32;i++)R.c[i]=side?product[c.a[i>>1]][a.c[i&7]]:product[cap5(c,insert(63^(1<<om),i))][b.c[insert(s,i)]];
 return side?demandAt(R,b,s,om):fast_demand(R,a,7);
}
#include "SparseMatch.h"
#ifndef FG_RICH_LIBRARY
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();initGB();init_cut_lookup();
 auto p3=capMinK(load(3,argv[1]),3),p2=p3;
 if(p3.size()!=6)return 3;
 vector<Raw> V;F f;C c;ifstream in(argv[2]);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(auto &q:c.a){int r;if(!(in>>r)||r<1||r>=18)return 4;q=r;}
  if(support(f)==31&&!hats(f))V.push_back({f,c});
 }
 if(V.size()!=12445)return 5;
 ofstream why(argv[4]);unordered_map<F,C,Hash> roots;
 for(int tag:shape){
  int s=tag%64,om=tag/64;auto cv=initMatch(s,om);SparseMatch sparse(cv);
  for(int side:{0}){
   int physical=63^(1<<(side?0:om));
   vector<int>I;for(int p=0;p<120;p++){
    bool ok=true;for(int m:{1,7,1<<om,s}){int k=insert(physical,m);ok&=pm[p][k]==k;}
    if(ok)I.push_back(p);
   }
   unordered_map<F,C,Hash>N;
   OrbitCaps reps(I);for(auto [b,u]:V){
    if(!om&&cabs(b))continue; // both rich and same omission: direct line promotion
    reps.addCaps(b,u,N);
   }
   uint64_t probed=0,r=0,gates=0;
   for(auto [a,c]:N){
    auto A=sparse.atoms(a,side);
    for(auto u:p2)for(auto v:p3){
     ++probed;
     auto m=maskFG(A,u,v);if(!rich(m))continue;++r;
     auto d=targetFG(c,u,v,s,om,side);
     if(any_of(d.a.begin(),d.a.end(),[](int q){return !q;})||!enoughGB(d,m))continue;++gates;
     raise(roots[m],d);
     why<<dec<<tag<<" "<<side<<" "<<hex<<u.f<<" "<<v.f<<" ";
     for(U x:a.b)why<<x<<" ";for(auto x:c.a)why<<unsigned(x)<<" ";
     for(U x:m.b)why<<x<<" ";why<<"\n";
    }
   }
   cout<<"GG "<<tag<<" unknown "<<side<<" known "<<N.size()<<" stabilizer "<<I.size()<<" examined "<<probed<<" rich "<<r<<" gated "<<gates<<endl;
  }
 }
 vector<pair<F,C>>rr(roots.begin(),roots.end());sort(rr.begin(),rr.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[3]);for(auto const&[m,c]:rr){for(U x:m.b)out<<hex<<x<<" ";for(auto z:c.a)out<<unsigned(z)<<" ";out<<endl;}
 cout<<"GG coarse literal roots "<<rr.size()<<endl;
}
#endif
