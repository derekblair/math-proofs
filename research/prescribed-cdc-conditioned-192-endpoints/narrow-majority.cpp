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

int main(int argc,char**argv){
 assert(argc==3);init();uint64_t limit=stoull(argv[2]),joins=0,same=0,pures=0;
 struct V{F f;int p;};
 struct Row{F f,r;int n,d;vector<V>T;};
 vector<Row>B;ifstream in(argv[1]);F f{};int n,d;
 while(in>>hex>>f[0]){
  for(int j=1;j<16;j++)in>>f[j];in>>dec>>n>>d;
  F r=img(f,R);Row b{f,r,n,d,{}};
  unordered_set<F,H> J;
  for(int p=0;p<720;p++){F v=img(r,actions[p]);if(J.insert(v).second)b.T.push_back({v,p});}
  B.push_back(move(b));
 }
 int mn=1024;
 for(int i=0;i<B.size();i++){
   Cache C(B[i].f);
   if(i%20==0)cout<<"row "<<i<<" joins "<<joins<<" min "<<mn<<endl;
   for(int j=i;j<B.size();j++)for(auto &b:B[j].T){
    if(joins==limit){cout<<"UNKNOWN at "<<joins<<endl;return 3;}
    joins++;F z=C.join(b.f,max(mn,512));int w=size(z);
    if(w<mn){mn=w;cout<<"exact minimum "<<mn<<" i/j "<<i<<"/"<<j<<" perm "<<b.p<<endl;
      for(U a:B[i].f)cout<<hex<<a<<" ";cout<<dec<<endl;
      for(U a:B[j].f)cout<<hex<<a<<" ";cout<<dec<<endl;}
    if(w>512)continue;
    if(pure(z,w)){pures++;continue;}
    cout<<"FOUND NONPURE at "<<i<<"/"<<j<<" perm "<<b.p<<" width "<<w<<"\n";return 42;
   }
 }
 cout<<"COMPLETE conditioned192 endpoint "<<B.size()<<" basis orbits "<<joins<<" exact products; min "<<mn<<", pure exceptions "<<pures<<endl;
}
