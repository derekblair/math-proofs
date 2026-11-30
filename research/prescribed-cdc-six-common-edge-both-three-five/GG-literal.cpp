#define FG_RICH_LIBRARY
#include "GG-rich.cpp"
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();initGB();init_cut_lookup();
 auto a=load(3,argv[1]),b=load(3,argv[1]);
 vector<Raw> W;F f;C c;ifstream in(argv[2]);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(auto &q:c.a){int r;if(!(in>>r)||r<1||r>=18)return 4;q=r;}
  if(support(f)==31&&!hats(f))W.push_back({f,c});
 }
 uint64_t seed=923032991;
 auto next=[&](int n){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed%n;};
 size_t checks=0;
 for(int sh:shape){
  int s=sh%64,om=sh/64;
  auto M=initMatch(s,om);SparseMatch sparse(M);
  for(int side=0;side<2;side++)for(int i=0;i<128;i++){
   auto [w,z]=W[next(W.size())];int p=next(120);w=tr(w,pl[p]);z=cp(z,p);
   auto u=a[next(a.size())],v=b[next(b.size())];
   auto A=atomsFG(w,M,side);
   for(auto &row:A)for(auto &f:row)f.add(tr(f,tau));
   if(A!=sparse.atoms(w,side))return 5;
   ++checks;
   auto m=maskFG(A,u,v);
   End R;for(int j=1;j<32;j++)R.c[j]=side?product[z.a[j>>1]][u.c[j&7]]:product[cap5(z,insert(63^(1<<om),j))][v.c[insert(s,j)]];
   auto d=targetFG(z,u,v,s,om,side);
   cout<<hex<<om<<" "<<s<<" "<<side<<" "<<u.f<<" "<<v.f<<" ";
   for(auto x:w.b)cout<<x<<" ";for(auto x:z.a)cout<<unsigned(x)<<" ";
   for(int j=1;j<32;j++)cout<<unsigned(R.c[j])<<" ";
   for(auto x:m.b)cout<<x<<" ";for(auto x:d.a)cout<<unsigned(x)<<" ";cout<<"\n";
  }
 }
 cerr<<"complete sparse vs dense literal atom tables "<<checks<<endl;
}
