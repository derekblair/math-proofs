#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"
#include <set>
using Shape=pair<int,int>;
using Perm=array<int,6>;
int ren(int x,Perm const&p){
 int q=0;for(int i=0;i<6;i++)if(x>>i&1)q|=1<<p[i];return q;
}
Shape rel(Shape x,Perm const&p){
 int a=ren(x.first,p),b=ren(x.second,p);
 return minmax(a,b);
}
void lower(){
 auto P4=P[4];
 sort(P4.begin(),P4.end(),[](auto const&a,auto const&b){int x=popcount(a.f),y=popcount(b.f);return x==y?a.f<b.f:x<y;});
 vector<Part> low;
 for(auto const&r:P4){
  if(none_of(low.begin(),low.end(),[&](auto const&x){return !(x.f&~r.f);}))low.push_back({r.f,{}});
 }
 for(auto const&r:P4){
  auto it=find_if(low.rbegin(),low.rend(),[&](auto const&x){return !(x.f&~r.f);});
  if(it==low.rend())abort();
  for(int j=0;j<16;j++)it->c[j]=mergeC[it->c[j]][r.c[j]];
 }
 P[4]=move(low);cerr<<"lower 4-support stencils "<<P[4].size()<<endl;
}
#ifndef EDGE_OVERLAP_ALL_LIBRARY
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;initC();ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 lower();
 vector<Perm> all;
 Perm p{0,1,2,3,4,5};do{all.push_back(p);}while(next_permutation(p.begin(),p.end()));
 array<Shape,4> shape{Shape{3,60},{7,56},{7,57},{15,51}};
 ofstream out(argv[2]);
 for(int x=0;x<4;x++){
  auto a=shape[x];
  vector<Perm> aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
  auto left=overlapEnds(a.first,a.second);auto L=groups(left);
  for(int y=x;y<4;y++){
   if(y<3&&(y<2||x!=2))continue;
   if(argc==4&&atoi(argv[3])!=10*x+y)continue;
   set<Shape> reps;
   for(auto const&p:all){
    auto b=rel(shape[y],p),g=b;
    for(auto const&q:aut)g=min(g,rel(b,q));
    reps.insert(g);
   }
   size_t raws=0,gated=0,totalDisj=0,totalFull=0;
   for(auto b:reps){
    auto right=overlapEnds(b.first,b.second);auto R=groups(right);
    uint64_t gates=0,disj=0,full=0;
    for(auto const&[la,A]:L)for(auto const&[rb,B]:R){
     bool cut=true;for(int i=0;i<6;i++)if(!ok[la[i]][rb[i]]){cut=false;break;}
     if(!cut)continue;gates+=uint64_t(A.size())*B.size();
     for(int i:A)for(int j:B){
      auto const&f=left[i];auto const&g=right[j];
      if(match(f,g))continue;++disj;
      bool pass=true;
      for(int m=1;m<32;m++)if(!ok[f.c[m]][g.c[m]]){pass=false;break;}
      if(!pass)continue;
      if(++full<=1000)out<<x<<" "<<y<<" "<<b.first<<" "<<b.second<<" "<<hex<<f.u<<" "<<f.v<<" "<<g.u<<" "<<g.v<<dec<<endl;
     }
    }
    raws+=uint64_t(left.size())*right.size();gated+=gates;totalDisj+=disj;totalFull+=full;
    cerr<<"PAIR "<<x<<y<<" "<<b.first<<" "<<b.second<<" raw "<<uint64_t(left.size())*right.size()<<" singleton "<<gates<<" disj "<<disj<<" full "<<full<<endl;
   }
   cerr<<"DONE "<<x<<" "<<y<<" shapes "<<reps.size()<<" raw "<<raws<<" singleton "<<gated<<" disj "<<totalDisj<<" full "<<totalFull<<endl;
  }
 }
}

#endif
