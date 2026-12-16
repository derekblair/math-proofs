#include <numeric>
#include <cassert>
#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
#include "thin5_cohort.hpp"
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 vector<vector<Part>> refinement[5];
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
 Shape a{3,60};Shape e{7,56};vector<Perm>aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
 auto L=endpoints(3);set<tuple<int,int,int>>reps;
 for(auto const&p:all){auto b=rel(e,p);
  for(int z=1;z<64;z++)if(popcount(unsigned(z))==5){
   auto g=tuple{b.first,b.second,z};for(auto const&q:aut){auto bq=rel(b,q);g=min(g,tuple{bq.first,bq.second,ren(z,q)});}reps.insert(g);
  }
 }
 auto TW=buildThin(argv[2]);
 U ct=0,ct2=0;
 for(auto [b,c,z]:reps){
  auto R=endpoints(b);U n=0;
  Shape target{b,c};
  vector<int> autos;
  for(auto q:aut)if(rel(target,q)==target&&ren(z,q)==z){
   int v[5],rn=0;for(int j=0;j<6;j++)if(z>>j&1)v[rn++]=j;
   for(int i=0;i<120;i++){
    bool yes=true;
    for(int j=0;j<5;j++)if(!(pm[i][1<<j]& (1<<int(find(v,v+5,q[v[j]])-v)))){yes=false;break;}
    if(yes){autos.push_back(i);break;}
   }
  }
  vector<int> scan;
  for(int p=0;p<TW.size();p++){
   bool keep=true;
   for(int i:autos)if(tr(TW[p].name,pl[i])<TW[p].name){keep=false;break;}
   if(keep)scan.push_back(p);
  }
  cerr<<"AUT "<<b<<" "<<z<<" "<<autos.size()<<" stencils "<<scan.size()<<endl;

  int B=(scan.size()+63)/64;
  vector<U> ix(256*B);
  array<int,256> occ{};
  for(int k=0;k<scan.size();k++)for(auto q:TW[scan[k]].f){ix[q*B+k/64]|=1ull<<(k%64);occ[q]++;}
  vector<int> order(256);iota(order.begin(),order.end(),0);
  sort(order.begin(),order.end(),[&](int x,int y){return occ[x]>occ[y];});
  for(int i=0;i<L.size();i++)for(int j=0;j<R.size();j++){
    auto const&X=L[i];auto const&Y=R[j];
    F allowed;
    array<U,16> diff{};
    int pal[4]{0,2,1,3};
    for(int w=0;w<16;w++)for(U v=X.f[w];v;v&=v-1){
     int y=64*w+countr_zero(v),q=0;
     for(int r=0;r<5;r++)q|=pal[y>>(2*r)&3]<<(2*r);
     for(int s=0;s<16;s++)for(U x=Y.f[s];x;x&=x-1){
      int u=q^(64*s+countr_zero(x));diff[u>>6]|=1ull<<(u&63);
     }
    }
    for(int x=0;x<256;x++){int q=packed(z,x,false);if(!(diff[q>>6]>>(q&63)&1))allowed.set(x);}
    ct+=scan.size();
    vector<int> forbid;for(int x:order)if(!allowed.has(x)&&occ[x])forbid.push_back(x*B);
    for(int k=0;k<B;k++){
      U w=k==B-1&&scan.size()%64?(1ull<<(scan.size()%64))-1:~U(0);
      for(int o:forbid){w&=~ix[o+k];if(!w)break;}
      for(;w;w&=w-1){
        int p=scan[64*k+countr_zero(w)];
        bool yes=true;for(int m=1;m<32;m++)if(!ok[product[X.c[m]][d5(TW[p],insert(z,m))]][Y.c[m]]){yes=false;break;}
        if(yes){cout<<b<<" "<<z<<" "<<i<<" "<<p<<" "<<j<<endl;++n;}
      }
    }
  }
  ct2+=n;cerr<<"PAT "<<b<<" "<<z<<" "<<n<<endl;
 }
 cerr<<"DONE "<<reps.size()<<" joins "<<ct<<" coarse ghosts "<<ct2<<endl;
}
