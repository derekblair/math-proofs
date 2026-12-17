#define main base_main
#include "profiles.cpp"
#undef main
struct Arm{F f,r;int i,k,n;string tree;};
F monoPartition(F const&a,int i){
 // Marks outside the actual support of a are absent; i is its isolated mono fork limb.
 int b=(1<<i)&31,A=b,B=b*32,C=A^B;
 F f{};each(a,[&](int x){on(f,L[x]^C);on(f,R[x]^B);});return f;
}
struct Cache{
 array<F,1024> Fm;
 explicit Cache(F const&a){
  F l=img(a,L),t=img(l,T);
  for(int x=0;x<1024;x++){
   int y=T[x];
   for(int j=0;j<16;j++)Fm[x][j]=off(l[j^(x>>6)],x&63)|off(t[j^(y>>6)],y&63);
  }
 }
 F join(F const&b,int cutoff)const{
  F x{};int done=0;
  for(int i=0;i<16;i++)for(U z=b[i];z;z&=z-1){
   auto const&t=Fm[i*64+__builtin_ctzll(z)];
   for(int j=0;j<16;j++)x[j]|=t[j];
   if(++done%4==0&&size(x)>cutoff)return x;
  }
  return x;
 }
};
bool possible(int a,int b){
 for(int r=0,h=1;r<=6;r++,h*=2){
  int x=max((a+h-1)/h,10-r),y=max((b+h-1)/h,10-r);
  if((x+y-1)*h<=512)return true;
 }
 return false;
}

struct ProperRow{int s,n;array<U,4>w;string tr;};
pair<F,string> expand(ProperRow const&a,int base){
 int p[5];int t=base;for(int i=0;i<5;i++)if(a.s>>i&1)p[i]=t++;
 F o{};
 for(int i=0;i<256;i++)if(a.w[i>>6]>>(i&63)&1){
  int u=i>>4,v=i&15;u|=parity(u)<<4;v|=(1^parity(v))<<4;
  int x=0,y=0;for(int j=0;j<5;j++)if(a.s>>j&1){x|=(u>>j&1)<<p[j];y|=(v>>j&1)<<p[j];}
  on(o,32*(x&31)+(y&31));
 }
 string tr=a.tr;for(auto &x:tr)if(x>='0'&&x<='4'){assert(a.s>>(x-'0')&1);x='0'+p[x-'0'];}
 return {o,tr};
}
F exact(F const&a,F const&b){
 F q{};each(a,[&](int x){each(b,[&](int y){on(q,L[x]^R[y]);on(q,R[x]^L[y]);});});return q;
}
struct Rw{F f;string o;vector<F> rp;int k;};
int main(int argc,char**argv){
 assert(argc==4);init();U limit=stoull(argv[3]);
 vector<ProperRow> P[6];ifstream in(argv[1]),tr(argv[2]);int s,n,o;string q;
 while(in>>dec>>s>>n>>o){
  array<U,4>w{};for(auto&x:w)in>>hex>>x;tr>>q;
  P[popcount(unsigned(s))].push_back({s,n,w,q});
 }
 vector<Rw>D;unordered_set<F,H> have;
 for(int k=1;k<=3;k++)for(int i=0;i<P[k].size();i++)for(int j=0;j<P[6-k].size();j++){
  if(k==3&&i>j)continue;
  auto a=expand(P[k][i],0),b=expand(P[6-k][j],k);
  F z=exact(a.first,b.first);
  assert(size(z)==2*P[k][i].n*P[6-k][j].n);
  if(pure(z,size(z))){cout<<"seed pure "<<k<<"/"<<6-k<<endl;continue;}
  if(!have.insert(normalize(z)).second)continue;
  Rw r{z,"("+a.second+","+b.second+")",{},k};unordered_set<F,H> ids;auto v=img(z,R);
  for(auto&p:actions){F x=img(v,p);if(ids.insert(x).second)r.rp.push_back(x);}
  D.push_back(move(r));
 }
 cout<<"disjoint top arm basis "<<D.size()<<" orbits"<<endl;
 ofstream out("DISJOINT.out"),w("DISJOINT-trees.txt");
 for(auto&x:D){w<<x.o<<endl;out<<x.k<<" "<<size(x.f)<<" "<<x.rp.size();for(U z:x.f)out<<" "<<hex<<z;out<<dec<<endl;}
 int best[4][4];for(auto &a:best)fill(a,a+4,1024);
 U calls=0,period=0;
 for(int i=0;i<D.size();i++){
  Cache C(D[i].f);
  for(int j=i;j<D.size();j++){
   int &mn=best[D[i].k][D[j].k];
   for(auto&f:D[j].rp){
    if(calls==limit){cout<<"UNKNOWN "<<calls<<endl;return 3;}
    ++calls;F z=C.join(f,max(mn,512));int n=size(z);
    if(n<mn)mn=n;if(n>512)continue;
    if(pure(z,n)){++period;continue;}
    cout<<"COUNTEREXAMPLE to majority subroute "<<i<<" "<<j<<" width "<<n<<endl;return 42;
   }
  }
 }
 cout<<"COMPLETE disjoint-top terminal "<<calls<<" exact, "<<period<<" pure exceptions"<<endl;
 for(int i=1;i<=3;i++)for(int j=i;j<=3;j++)cout<<"split "<<i<<"/"<<j<<" minimum "<<best[i][j]<<endl;
}
