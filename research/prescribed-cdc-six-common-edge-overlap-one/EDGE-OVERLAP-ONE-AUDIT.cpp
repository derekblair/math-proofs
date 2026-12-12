#define EDGE_SMALL_LIBRARY
#include "EDGE-SMALL-AUDIT.cpp"
#include <map>

vector<End> overlapEnds(int left,int right){
 vector<End>E;
 auto const&A=P[popcount(unsigned(left))],&B=P[popcount(unsigned(right))];
 for(auto const&a:A)for(auto const&b:B){
  End e;e.u=a.f;e.v=b.f;
  for(int m=1;m<32;m++)e.c[m]=product[a.c[insert(left,m)]][b.c[insert(right,m)]];
  for(U S=a.f;S;S&=S-1){
   int w=packed(left,countr_zero(S),true);
   for(U T=b.f;T;T&=T-1){
    int z=w^packed(right,countr_zero(T),false);
    int q=flip6(z);e.f[z>>6]|=1ull<<(z&63);e.f[q>>6]|=1ull<<(q&63);
   }
  }
  E.push_back(move(e));
 }
 return E;
}
using Key=array<uint8_t,6>;
map<Key,vector<int>> groups(vector<End>const&S){
 map<Key,vector<int>>G;
 array<int,6> m{1,2,4,8,16,31};
 for(int j=0;j<S.size();j++){
  Key a;for(int i=0;i<6;i++)a[i]=S[j].c[m[i]];
  G[a].push_back(j);
 }
 return G;
}
#ifndef EDGE_OVERLAP_LIBRARY
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 4;
 auto left=overlapEnds(7,57);auto L=groups(left);
 cerr<<"overlap endpoint left "<<left.size()<<" singleton groups "<<L.size()<<endl;
 if(argc==4&&string(argv[3])=="literal"){
  for(int i=0;i<int(left.size());i+=1009){
   auto const&e=left[i];
   cout<<dec<<7<<" "<<i<<hex<<" "<<e.u<<" "<<e.v;
   for(U q:e.f)cout<<" "<<q;
   for(int m=1;m<32;m++)cout<<" "<<unsigned(e.c[m]);
   cout<<'\n';
  }
  return 0;
 }
 ofstream out(argv[2]);
 for(int s:{24,10,6,9,3,25,11,7}){
  if(argc==4&&atoi(argv[3])!=s)continue;
  auto right=endpoints(s);auto R=groups(right);
  uint64_t gates=0,compat=0,disj=0,full=0;
  for(auto const&[a,A]:L)for(auto const&[b,B]:R){
   bool cut=true;for(int i=0;i<6;i++)if(!ok[a[i]][b[i]]){cut=false;break;}
   if(!cut)continue;++gates;compat+=uint64_t(A.size())*B.size();
   for(int i:A)for(int j:B){
    auto const&f=left[i];auto const&g=right[j];
    if(match(f,g))continue;++disj;
    bool pass=true;
    for(int m=1;m<32;m++)if(!ok[f.c[m]][g.c[m]]){pass=false;break;}
    if(!pass)continue;
    if(++full<=1000)out<<s<<" "<<hex<<f.u<<" "<<f.v<<" "<<g.u<<" "<<g.v<<dec<<endl;
   }
  }
  cerr<<"DONE shape "<<s<<" right "<<right.size()<<" raw "<<uint64_t(left.size())*right.size()<<" groups "<<R.size()<<" compatible sig "<<gates<<" singleton gate "<<compat<<" color disj "<<disj<<" all cuts "<<full<<endl;
 }
}

#endif
