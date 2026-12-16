#include <functional>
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
End makeEnd(int subset,Part const&a,Part const&b){
 int other=subset^63;End e;e.u=a.f;e.v=b.f;
 for(int m=1;m<32;m++)e.c[m]=product[a.c[insert(subset,m)]][b.c[insert(other,m)]];
 for(U S=a.f;S;S&=S-1){
  int w=packed(subset,countr_zero(S),true);
  for(U T=b.f;T;T&=T-1){
   int z=w|packed(other,countr_zero(T),false),q=flip6(z);
   e.f[z>>6]|=1ull<<(z&63);e.f[q>>6]|=1ull<<(q&63);
  }
 }
 return e;
}
bool scalarCap(End const&X,End const&Y,int z){
 vector<int>S;
 for(int q=0;q<256;q++){
  Twig singleton{{q},0,0};
  int tau=0,ta[4]{0,1,3,2};for(int j=0;j<4;j++)tau|=ta[(q>>(2*j))&3]<<(2*j);
  if(!match(graftRich(X,z,singleton),Y)&&!match(graftRich(X,z,Twig{{tau},0,0}),Y))S.push_back(q);
 }
 int achievable[32]{};
 for(int q:S){
  int t=1;for(int j=0;j<4;j++)t^=(q>>(2*j))&3;
  q|=t<<8;
  for(int m=1;m<31;m++){int w=0;for(int j=0;j<5;j++)if(m>>j&1)w^=q>>(2*j)&3;achievable[m]|=1<<w;}
 }
 for(int m=1;m<32;m++){
  int h=insert(z,m),id;
  if(h==0)id=idC(pt(0,1));else if(h==31)id=idC(pt(1,0));else{
   int r=achievable[h];if((r&12)!=12)return false;
   int g=r&3;id=idC(g==3?pt(4,4):g==2?pt(1,2):g==1?pt(2,1):pt(1,1));
  }
  if(!ok[product[X.c[m]][id]][Y.c[m]])return false;
 }
 array<U,4> F{};for(int q:S)F[q>>6]|=1ull<<(q&63);
 cout<<"TARGET "<<S.size();for(U u:F)cout<<" "<<hex<<u<<dec;cout<<endl;
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 vector<vector<Part>> refinement[5];
 for(auto const&t:P[2])refinement[2].push_back({t});
 for(k=3;k<=4;k++){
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
  for(int z=1;z<64;z++)if(popcount(unsigned(z))==4){
   auto g=tuple{b.first,b.second,z};for(auto const&q:aut){auto bq=rel(b,q);g=min(g,tuple{bq.first,bq.second,ren(z,q)});}reps.insert(g);
  }
 }
 auto TW=rich();
 U check=0,full=0,ct=0,ct2=0; ifstream ghost(argv[2]);int b,z,i,p0,j;
 while(ghost>>b>>z>>i>>p0>>j){
  int n3=P[3].size();
  int n4=P[4].size();
  array<int,4> which{i/n4,i%n4,j/n3,j%n3}, types{2,4,3,3};
  array<Part,4> cur{P[2][which[0]],P[4][which[1]],P[3][which[2]],P[3][which[3]]};
  array<int,4> order{0,1,2,3};
  auto pc=[&](int i)->vector<Part> const &{return refinement[types[i]][which[i]];};
  sort(order.begin(),order.end(),[&](int i,int j){return pc(i).size()<pc(j).size();});
  function<void(int)> f=[&](int dep){
   auto X=makeEnd(3,cur[0],cur[1]);auto Y=makeEnd(b,cur[2],cur[3]);
   for(int m=1;m<32;m++){int u=insert(z,m), d=u==0?idC(pt(0,1)):u==31?idC(pt(1,0)):idC(pt(4,4)); if(!ok[product[X.c[m]][d]][Y.c[m]])return;}
   if(++check>15000000)throw 3;
   if(match(graftRich(X,z,TW[p0]),Y))return;
   if(dep==4){if(!scalarCap(X,Y,z))return;cout<<"GHOST "<<b<<" "<<z<<" "<<p0;
    for(auto p:cur)cout<<" "<<hex<<p.f<<dec;
    cout<<endl;++full;return;
   }
   int t=order[dep];auto prev=cur[t];
   for(auto const&v:pc(t)){cur[t]=v;f(dep+1);}
   cur[t]=prev;
  };
  try{f(0);}catch(int){cerr<<"UNKNOWN checked "<<check<<" cases, sources "<<ct<<endl;return 3;}
  ++ct;
 }
 cerr<<"DONE exact refinements from "<<ct<<" lower candidates checked "<<check<<" full survivors "<<full<<endl;
 return 0;
}
