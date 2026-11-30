#define EH_FRONT_ONLY
#include "EH-thin-front.cpp"
C needY(End const& R,Part const&u,int ss){
 C d;
 for(int m=0;m<16;m++){
  int x=(m&1)|((m&14)<<1), y=x|2;
  d.a[m]=cutLookup[cutIndex(m?R.c[x]:18,R.c[y],u.c[insert(ss,x)],u.c[insert(ss,y)])];
 }
 return d;
}
#ifndef EH_RICH_DIAGNOSTIC
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;
 init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}P[k].push_back(p);
 }
 vector<Part> small=P[4],only;for(auto p:small)if(canThree(p))only.push_back(p);
 auto first=capMin4(only),second=capMin4(small);
 vector<pair<F,C>> db;F v; C c;ifstream raw(argv[2]);
 while(raw>>hex>>v.b[0]>>v.b[1]>>v.b[2]>>v.b[3]){
  for(auto &z:c.a){int a;if(!(raw>>a)||a<1||a>=18)return 4;z=a;}
  if(support(v)==31&&!hats(v))db.emplace_back(v,c);
 }
 if(db.size()!=12445)return 5;
 int back[1024];fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 ofstream proofs(argv[4]); unordered_map<F,C,Hash> roots;
 for(auto [ss,om]:{pair{15,0},pair{15,1},pair{30,1}}){
  int shape=ss+64*om;auto const&lower=om?second:first;
  int cv[64][256];
  for(int r=0;r<64;r++)for(int q=0;q<256;q++){
   int z=phys5(q,om)^packed(ss,r,true),x=z&3;
   cv[r][q]=x==2?back[z]:x==3?back[flip6(z)]:-1;
  }
  vector<int>S;for(int p=0;p<120;p++){
   if(!om&&pm[p][7]==7)S.push_back(p);
   if(om&&ss==15&&pm[p][1]==1&&pm[p][6]==6)S.push_back(p);
   if(om&&ss==30&&pm[p][1]==1&&pm[p][16]==16)S.push_back(p);
  }
  if(S.size()!=(!om?12:ss==15?4:6))return 6;
  for(int side=0;side<2;side++){
   unordered_map<F,C,Hash> known;
   for(auto [b,u]:db)for(int p=0;p<120;p++){
    F w=tr(b,pl[p]),h=w;for(int q:S)h=min(h,tr(w,pl[q]));
    c=cp(u,p);
    for(int q:S)if(tr(w,pl[q])==h)raise(known[h],cp(c,q));
   }
   uint64_t checked=0,rc=0,gated=0,last=0;
   for(auto const&[knownF,knownC]:known){
    array<F,64> atoms{};
    if(side==0){each(knownF,[&](int q){for(int i=0;i<64;i++)if(cv[i][q]>=0)atoms[i].set(cv[i][q]);});}
    else for(int i=0;i<64;i++)for(int q=0;q<256;q++)if(int z=cv[i][q];z>=0&&(knownF.b[z>>6]>>(z&63)&1))atoms[i].set(q);
    for(auto const& b:lower){
     ++checked;F used;for(U t=b.f;t;t&=t-1)used.add(atoms[countr_zero(t)]);
     F m=tr(used,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|used.b[j]);
     if(!rich(m))continue;++rc;
     End R;
     for(int i=1;i<32;i++)R.c[i]=side?product[knownC.a[i>>1]][mono.c[i&1]]:product[cap5(knownC,insert(63^(1<<om),i))][b.c[insert(ss,i)]];
     auto d=side?(om?needY(R,b,ss):fast_demand(R,b,ss)):fast_demand(R,mono,1);
     if(any_of(d.a.begin(),d.a.end(),[](int q){return !q;}))continue;
     ++gated;if(!enoughGB(d,m))continue;++last;
     raise(roots[m],d);
     if(argc==6)continue;
     proofs<<dec<<shape<<" "<<side<<" "<<hex<<b.f<<" ";
     for(U x:knownF.b)proofs<<x<<" ";for(auto x:knownC.a)proofs<<unsigned(x)<<" ";
     for(U x:m.b) proofs<<x<<" ";proofs<<"\n";
    }
   }
   cout<<shape<<" unknown "<<(side?"G":"E")<<" known "<<known.size()<<" checked "<<checked<<" rich "<<rc<<" cuts "<<gated<<" scalar "<<last<<endl;
  }
 }
 vector<pair<F,C>> rr(roots.begin(),roots.end());sort(rr.begin(),rr.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[3]);for(auto [h,c]:rr){for(U x:h.b)out<<hex<<x<<" ";for(auto z:c.a)out<<unsigned(z)<<" ";out<<endl;}
 cout<<"E/H rich coarse targets "<<rr.size()<<endl;
}
#endif
