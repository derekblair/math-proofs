#define EG_DIFF_DIAGNOSTIC
#include "EG-diff-rich.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 vector<Part> small;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}if(k==3)small.push_back(p);
 }
 vector<pair<F,C>> big;F v;C c;ifstream raw(argv[2]);
 while(raw>>hex>>v.b[0]>>v.b[1]>>v.b[2]>>v.b[3]){
  for(auto &z:c.a){int a;if(!(raw>>a)||a<1||a>=18)return 4;z=a;}
  if(support(v)==31&&!hats(v))big.emplace_back(v,c);
 }
 uint64_t seed=923032991;
 auto next=[&](int n){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed%n;};
 int back[1024];fill(begin(back),end(back),-1);for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 for(auto [omit,s]:{pair{0,7},pair{1,7},pair{1,14}})for(int side=0;side<2;side++)for(int i=0;i<128;i++){
  auto [w,d]=big[next(big.size())];int p=next(120);w=tr(w,pl[p]);d=cp(d,p);
  auto b=small[next(small.size())];F a;
  for(U t=b.f;t;t&=t-1)for(int q=0;q<256;q++){
   int r=countr_zero(t),z=phys5(q,omit)^packed(s,r,true),x=z&3;
   int other=x==2?back[z]:x==3?back[flip6(z)]:-1;
   if(other<0)continue;
   int wq=side?other:q;
   if(w.b[wq>>6]>>(wq&63)&1)a.set(side?q:other);
  }
  F m=tr(a,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|a.b[j]);
  End R;
  for(int j=1;j<32;j++)R.c[j]=side?product[d.a[j>>1]][mono.c[j&1]]:product[cap5(d,insert(63^(1<<omit),j))][b.c[insert(s,j)]];
  auto req=side?(omit?needY(R,b,s):fast_demand(R,b,s)):fast_demand(R,mono,1);
  cout<<hex<<omit<<" "<<s<<" "<<side<<" "<<b.f<<" ";
  for(auto z:w.b)cout<<z<<" ";for(auto z:d.a)cout<<unsigned(z)<<" ";
  for(int j=1;j<32;j++)cout<<unsigned(R.c[j])<<" ";
  for(auto z:m.b)cout<<z<<" ";for(auto z:req.a)cout<<unsigned(z)<<" ";cout<<"\n";
 }
}
