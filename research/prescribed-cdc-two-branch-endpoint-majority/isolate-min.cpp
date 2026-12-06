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
 assert(argc==4);init();uint64_t limit=stoull(argv[3]),checked=0,skipped=0,pureN=0;
 vector<Arm>S;ifstream in(argv[1]),tr(argv[2]);string w;int s,n,o;
 vector<vector<Arm>> labelled;
 while(in>>dec>>s>>n>>o){
  array<U,4> u;for(auto&a:u)in>>hex>>a;tr>>w;if(s!=31)continue;
  F f{};for(int i=0;i<256;i++)if(u[i>>6]>>(i&63)&1){
   int p=i>>4,v=i&15;p|=parity(p)<<4;v|=(1^parity(v))<<4;on(f,32*p+v);
  }
  F base=monoPartition(f,5);assert(size(base)==2*n);
  int row=S.size();S.push_back({base,img(base,R),5,row,2*n,w});labelled.push_back({});
  unordered_set<F,H> seen[6];
  for(int p=0;p<720;p++){
   int j=perms[p][5];if(j==5)continue;F v=img(base,actions[p]);
   if(!seen[j].insert(v).second)continue;
   string q=w;for(char& c:q)if(c>='0'&&c<='4')c='0'+perms[p][c-'0'];
   labelled.back().push_back({v,img(v,R),j,row,2*n,q});
  }
 }
 int mn=1024;
 for(int i=0;i<S.size();i++){
  Cache c(S[i].f);
  if(i%20==0)cout<<"row "<<i<<" exact "<<checked<<" skipped "<<skipped<<" pure "<<pureN<<endl;
  for(int j=i;j<S.size();j++){
   for(auto&b:labelled[j]){
    if(checked==limit){cout<<"UNKNOWN at "<<checked<<" exact"<<endl;return 3;}
    ++checked;F z=c.join(b.r,max(mn,512));int w=size(z);
    if(w<mn){mn=w;cout<<"new exact min "<<mn<<" children ("<<S[i].tree<<",5) and ("<<b.tree<<","<<b.i<<")"<<endl;}
    if(w>512)continue;
    if(pure(z,w)){++pureN;continue;}
    cout<<"FOUND literal width "<<w<<" left ("<<S[i].tree<<",5) right ("<<b.tree<<","<<b.i<<")"<<endl;
    return 42;
   }
  }
 }
 cout<<"COMPLETE unequal isolated marks "<<checked<<" exact joins "<<skipped<<" Kneser skips "<<pureN<<" pure exceptions; exact minimum "<<mn<<endl;
}
