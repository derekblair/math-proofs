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
 assert(argc==4);init();U cap=stoull(argv[3]),joins=0;
 vector<F>T;ifstream D(argv[1]),N(argv[2]);int k,n,o,d;F f{};
 while(D>>dec>>k>>n>>o){
  for(auto &x:f)D>>hex>>x;
  unordered_set<F,H> ids;F v=img(f,R);
  for(auto&p:actions){F x=img(v,p);if(ids.insert(x).second)T.push_back(x);}
 }
 int minimum=1024,pureN=0,pairs=0;
 while(N>>hex>>f[0]){
  for(int i=1;i<16;i++)N>>hex>>f[i];N>>dec>>n>>d;
  if(pairs++%20==0)cout<<"left "<<pairs<<" exact "<<joins<<" min "<<minimum<<endl;
  Cache C(f);
  for(auto&b:T){
   if(joins==cap){cout<<"UNKNOWN "<<joins<<" labelled right "<<T.size()<<endl;return 3;}
   ++joins;F z=C.join(b,max(minimum,512));int w=size(z);minimum=min(minimum,w);
   if(w>512)continue;
   if(pure(z,w)){++pureN;continue;}
   cout<<"FOUND at-most512 nonpure "<<w<<endl;return 42;
  }
 }
 cout<<"COMPLETE mixed endpoint 192/disjoint "<<pairs<<" by "<<T.size()<<" exact "<<joins<<" min "<<minimum<<" pure "<<pureN<<endl;
}
