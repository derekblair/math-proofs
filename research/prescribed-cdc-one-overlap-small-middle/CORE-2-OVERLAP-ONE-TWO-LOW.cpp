#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
End graftTwo(End const&e,int marks,Part const&v){
 End a;a.u=e.u;a.v=e.v;
 for(int m=1;m<32;m++)a.c[m]=product[e.c[m]][v.c[insert(marks,m)]];
 int pal[4]{0,2,1,3};
 for(int w=0;w<16;w++)for(U S=e.f[w];S;S&=S-1){
  int z=64*w+countr_zero(S),q=0;
  for(int i=0;i<5;i++)q|=pal[z>>(2*i)&3]<<(2*i);
  for(U b=v.f;b;b&=b-1){
   int y=q^packed(marks,countr_zero(b),false),r=flip6(y);
   a.f[y>>6]|=1ull<<(y&63);a.f[r>>6]|=1ull<<(r&63);
  }
 }
 return a;
}
End makeEnd(int subset,int other,Part const&a,Part const&b){
 End e;e.u=a.f;e.v=b.f;
 for(int m=1;m<32;m++)e.c[m]=product[a.c[insert(subset,m)]][b.c[insert(other,m)]];
 for(U S=a.f;S;S&=S-1){
  int w=packed(subset,countr_zero(S),true);
  for(U T=b.f;T;T&=T-1){
   int z=w^packed(other,countr_zero(T),false),q=flip6(z);
   e.f[z>>6]|=1ull<<(z&63);e.f[q>>6]|=1ull<<(q&63);
  }
 }
 return e;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;initC();ifstream in(argv[1]);int k;U f;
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
 Shape a{7,57};Shape e{7,56};vector<Perm>aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
 vector<End>L;for(auto const&x:P[3])for(auto const&y:P[4])L.push_back(makeEnd(7,57,x,y));set<tuple<int,int,int>>reps;
 for(auto const&p:all){auto b=rel(e,p);
  for(int z=1;z<64;z++)if(popcount(unsigned(z))==2){
   auto g=tuple{b.first,b.second,z};for(auto const&q:aut){auto bq=rel(b,q);g=min(g,tuple{bq.first,bq.second,ren(z,q)});}reps.insert(g);
  }
 }
 Part Q{12,{}};for(auto const&x:P[2]){if((Q.f&x.f)!=Q.f)return 4;for(int m=0;m<4;m++)Q.c[m]=mergeC[Q.c[m]][x.c[m]];}
 U ct=0,ct2=0;
 for(auto [b,c,z]:reps){
  auto R=endpoints(b);U n=0;
  for(int i=0;i<L.size();i++){
   End a=graftTwo(L[i],z,Q);
   for(int j=0;j<R.size();j++){
    auto const&y=R[j];ct++;
    bool yes=true;for(int m=1;m<32;m++)if(!ok[a.c[m]][y.c[m]]){yes=false;break;}
    if(yes&&!match(a,y))cout<<b<<" "<<z<<" "<<i<<" "<<j<<endl,++n;
   }
  }
  ct2+=n;cerr<<"PAT "<<b<<" "<<z<<" "<<n<<endl;
 }
 cerr<<"DONE "<<reps.size()<<" joins "<<ct<<" coarse ghosts "<<ct2<<endl;
}
