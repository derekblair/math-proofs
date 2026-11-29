#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;initC();ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[3].size()!=58||P[4].size()!=9011)return 3;
 auto P4=P[4];lower();auto P4lo=P[4];
 vector<int> ref;
 for(auto const&a:P4){
  auto it=find_if(P4lo.rbegin(),P4lo.rend(),[&](auto const&x){return !(x.f&~a.f);});
  if(it==P4lo.rend())return 4;
  ref.push_back(P4lo.rend()-it-1);
 }
 if(argc==4&&string(argv[3])=="cohorts"){
  for(int i=0;i<P4.size();i++)cout<<hex<<P4[i].f<<" "<<P4lo[ref[i]].f<<endl;
  cout<<"END"<<endl;
  for(auto const&x:P4lo){
   cout<<hex<<x.f;
   for(unsigned q:x.c)cout<<" "<<q;
   cout<<endl;
  }
  return 0;
 }
 auto endpointsX=[&](Shape s,bool exact) {
  P[4]=exact?P4:P4lo;
  return overlapEnds(s.first,s.second);
 };
 auto cohort=[&](Shape s,size_t n){
  vector<vector<int>>G(n);
  bool first4=popcount(unsigned(s.first))==4;
  for(int i=0;i<P[3].size();i++)for(int j=0;j<P4.size();j++){
   int a=first4 ? ref[j]*P[3].size()+i : i*P4lo.size()+ref[j];
   int b=first4 ? j*P[3].size()+i : i*P4.size()+j;
   G[a].push_back(b);
  }
  return G;
 };
 ofstream out(argv[2]);Shape a{7,57};
 auto L=endpointsX(a,false),Lact=endpointsX(a,true);auto Ls=groups(L);auto LC=cohort(a,L.size());
 vector<Perm>all,aut;Perm p{0,1,2,3,4,5};
 do{all.push_back(p);if(rel(a,p)==a)aut.push_back(p);}while(next_permutation(p.begin(),p.end()));
 set<Shape> reps;
 for(auto const&p:all){
  auto b=rel(a,p),g=b;for(auto const&q:aut)g=min(g,rel(b,q));reps.insert(g);
 }
 uint64_t cand=0,rawN=0,cuts=0,disj=0,verify=0;
 for(auto b:reps){
  auto R=endpointsX(b,false),Ract=endpointsX(b,true);auto Rs=groups(R);auto RC=cohort(b,R.size());
  size_t prospective=0,act=0,gate=0,diff=0,final=0;
  for(auto const&[la,A]:Ls)for(auto const&[rb,B]:Rs){
   bool cut=true;for(int t=0;t<6;t++)if(!ok[la[t]][rb[t]]){cut=false;break;}
   if(!cut)continue;
   for(int i:A)for(int j:B){
    if(match(L[i],R[j]))continue;
    cut=true;for(int m=1;m<32;m++)if(!ok[L[i].c[m]][R[j].c[m]]){cut=false;break;}
    if(!cut)continue;++prospective;
    for(int r:LC[i])for(int s:RC[j]){
     ++act;auto const&x=Lact[r];auto const&y=Ract[s];
     cut=true;for(int m:{1,2,4,8,16,31})if(!ok[x.c[m]][y.c[m]]){cut=false;break;}
     if(!cut)continue;++gate;
     if(match(x,y))continue;++diff;
     cut=true;for(int m=1;m<32;m++)if(!ok[x.c[m]][y.c[m]]){cut=false;break;}
     if(!cut)continue;
     if(++final<=1000)out<<b.first<<" "<<b.second<<" "<<hex<<x.u<<" "<<x.v<<" "<<y.u<<" "<<y.v<<dec<<endl;
    }
   }
  }
  cand+=prospective;rawN+=act;cuts+=gate;disj+=diff;verify+=final;
  cerr<<"PAIR "<<b.first<<" "<<b.second<<" candidates "<<prospective<<" exact "<<act<<" singleton "<<gate<<" disjoint "<<diff<<" allcut "<<final<<endl;
 }
 cerr<<"DONE shapes "<<reps.size()<<" candidates "<<cand<<" exact "<<rawN<<" singleton "<<cuts<<" disjoint "<<disj<<" allcut "<<verify<<endl;
}
