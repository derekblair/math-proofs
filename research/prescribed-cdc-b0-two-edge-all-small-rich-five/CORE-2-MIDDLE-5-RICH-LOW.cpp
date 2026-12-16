#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
struct Twig {
 vector<int> f; int kind,anchor;
};
vector<Twig> rich(){
 vector<Twig>L;
 for(int k=0;k<2;k++)for(int a=0;a<16;a++){
  set<int> Q;
  for(int b=0;b<16;b++){
   int p=k?a:b,v=k?b:a;
   for(int d:{v,p^v}){
    int z=0;
    for(int i=0;i<4;i++)z|=((d>>i&1)+2*(p>>i&1))<<(2*i);
    Q.insert(z);
   }
  }
  L.push_back({{Q.begin(),Q.end()},k,a});
 }
 return L;
}
End graftRich(End const&e,int marks,Twig const&v){
 End a;
 for(int m=1;m<32;m++){
  int z=insert(marks,m),d=z==0?idC(pt(0,1)):z==31?idC(pt(1,0)):idC(pt(4,4));
  a.c[m]=product[e.c[m]][d];
 }
 int pal[4]{0,2,1,3};
 for(int w=0;w<16;w++)for(U S=e.f[w];S;S&=S-1){
  int z=64*w+countr_zero(S),q=0;
  for(int i=0;i<5;i++)q|=pal[z>>(2*i)&3]<<(2*i);
  for(int b:v.f){
   int y=q^packed(marks,b,false),r=flip6(y);
   a.f[y>>6]|=1ull<<(y&63);a.f[r>>6]|=1ull<<(r&63);
  }
 }
 return a;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 vector<vector<Part>> refinement[5];
 for(k=3;k<=3;k++){
  auto list=P[k];sort(list.begin(),list.end(),[](auto const&a,auto const&b){int x=popcount(a.f),y=popcount(b.f);return x==y?a.f<b.f:x<y;});
  vector<Part>low;
  for(auto const&t:list)if(none_of(low.begin(),low.end(),[&](auto const&q){return !(q.f&~t.f);}))low.push_back({t.f,{}});
  refinement[k].resize(low.size());for(auto const&t:list){
   auto it=find_if(low.rbegin(),low.rend(),[&](auto const&q){return !(q.f&~t.f);});
   if(it==low.rend())return 4;
   for(int m=0;m<(1<<k);m++)it->c[m]=mergeC[it->c[m]][t.c[m]];
   refinement[k][low.rend()-it-1].push_back(t);
  }
  P[k]=low;
  cerr<<k<<" stencils "<<low.size()<<endl;
 }
 vector<Perm>all;Perm p{0,1,2,3,4,5};do{all.push_back(p);}while(next_permutation(p.begin(),p.end()));
 Shape a{7,56};vector<Perm>aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
 auto L=endpoints(7);set<tuple<int,int,int>>reps;
 for(auto const&p:all){auto b=rel(a,p);
  for(int z=1;z<64;z++)if(popcount(unsigned(z))==5){
   auto g=tuple{b.first,b.second,z};for(auto const&q:aut){auto bq=rel(b,q);g=min(g,tuple{bq.first,bq.second,ren(z,q)});}reps.insert(g);
  }
 }
 auto TW=rich();
 U ct=0,ct2=0;
 for(auto [b,c,z]:reps){
  auto R=endpoints(b);U n=0;
  for(int i=0;i<L.size();i++)for(int p=0;p<TW.size();p++){
   End a=graftRich(L[i],z,TW[p]);
   for(int j=0;j<R.size();j++){
    auto const&y=R[j];ct++;
    if(match(a,y))continue;
    bool yes=true;for(int m=1;m<32;m++)if(!ok[a.c[m]][y.c[m]]){yes=false;break;}
    if(yes)cout<<b<<" "<<z<<" "<<i<<" "<<p<<" "<<j<<endl,++n;
   }
  }
  ct2+=n;cerr<<"PAT "<<b<<" "<<z<<" "<<n<<endl;
 }
 cerr<<"DONE "<<reps.size()<<" joins "<<ct<<" coarse ghosts "<<ct2<<endl;
}
