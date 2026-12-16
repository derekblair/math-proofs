#include <cassert>
#include <functional>
#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
#include "thin5_cohort.hpp"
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
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();ifstream in(argv[1]);int k;U f;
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
 auto TW=buildThin(argv[3]);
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
   for(int m=1;m<32;m++)if(!ok[product[X.c[m]][d5(TW[p0],insert(z,m))]][Y.c[m]])return;
   if(++check>15000000)throw 3;
   if(match(graftThin(X,z,TW[p0]),Y))return;
   if(dep==4){
    F allowed;
    array<U,16> diff{};
    int pal[4]{0,2,1,3};
    for(int w=0;w<16;w++)for(U v=X.f[w];v;v&=v-1){
     int k=64*w+countr_zero(v),q=0;
     for(int r=0;r<5;r++)q|=pal[k>>(2*r)&3]<<(2*r);
     for(int s=0;s<16;s++)for(U x=Y.f[s];x;x&=x-1){int u=q^(64*s+countr_zero(x));
      diff[u>>6]|=1ull<<(u&63);
     }
    }
    for(int x=0;x<256;x++){int q=packed(z,x,false);if(!(diff[q>>6]>>(q&63)&1))allowed.set(x);}
    bool open=false;
    for(auto const &r:TW[p0].members)if(containsF(allowed,r.f)){
     bool cuts=true;
     for(int m=1;m<32;m++){int h=insert(z,m),u=h<16?r.cap.a[h]:swapped[r.cap.a[31^h]];
      if(!ok[product[X.c[m]][u]][Y.c[m]]){cuts=false;break;}
     }
     if(cuts){open=true;break;}
    }
    if(!open)return;
    cout<<"GHOST "<<b<<" "<<z<<" "<<p0;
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
 return full?42:0;
}
