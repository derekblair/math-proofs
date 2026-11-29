#define ZERO_H_LIBRARY
#include "zero_h.cpp"
struct Part{U f; array<uint8_t,16> c;};
using Color=array<U,16>;
struct End{Color f{};array<uint8_t,32> c{};U u=0,v=0;};
vector<Part> P[5];

int insert(int u,int m){
 int z=0,k=0;
 for(int j=0;j<6;j++)if(u>>j&1)z|=(m>>j&1)<<k++;
 return z;
}
int packed(U u,int z, bool first){
 int t=1,q=0,k=0;
 int palette[4]={0,first?2:3,1,first?3:2};
 int last=-1;
 for(int j=0;j<6;j++)if(u>>j&1){
  ++k;
  if(k==popcount(u)){last=j;break;}
  int load=(z>>(2*(k-1)))&3;t^=load;
  if(j<5)q|=palette[load]<<(2*j);
 }
 if(last<5)q|=palette[t]<<(2*last);
 return q;
}
int flip6(int x){
 static int map[4]={0,1,3,2};
 int z=0;for(int k=0;k<5;k++)z|=map[(x>>(2*k))&3]<<(2*k);return z;
}
vector<End> endpoints(int subset){
 int other=subset^63;vector<End>E;
 auto const&A=P[popcount(unsigned(subset))],&B=P[popcount(unsigned(other))];
 for(auto const&a:A)for(auto const&b:B){
  End e;e.u=a.f;e.v=b.f;
  for(int m=1;m<32;m++)e.c[m]=product[a.c[insert(subset,m)]][b.c[insert(other,m)]];
  for(U S=a.f;S;S&=S-1){
   int w=packed(subset,countr_zero(S),true);
   for(U T=b.f;T;T&=T-1){
    int z=w|packed(other,countr_zero(T),false);
    int q=flip6(z);e.f[z>>6]|=1ull<<(z&63);e.f[q>>6]|=1ull<<(q&63);
   }
  }
  E.push_back(move(e));
 }
 return E;
}
bool match(End const&a,End const&b){
 for(int j=0;j<16;j++)if(a.f[j]&b.f[j])return true;return false;
}
#ifndef EDGE_SMALL_LIBRARY
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;initC();
 ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 cerr<<"catalogues "<<P[2].size()<<" "<<P[3].size()<<" "<<P[4].size()<<endl;
 if(argc==4&&string(argv[3])=="literal"){
  for(int subset:{3,5,12,7,11,13}){
   auto e=endpoints(subset);
   for(int i=0;i<int(e.size());i++)if(i%113==0){
    auto const&x=e[i];cout<<dec<<subset<<" "<<i<<hex<<" "<<x.u<<" "<<x.v;
    for(U q:x.f)cout<<" "<<q;
    for(int j=1;j<32;j++)cout<<" "<<unsigned(x.c[j]);
    cout<<'\n';
   }
  }
  return 0;
 }
 ofstream out(argv[2]);
 for(auto [s,t]:{pair{3,5},pair{3,12},pair{3,13},pair{3,7},pair{7,11}}){
  auto left=endpoints(s),right=endpoints(t);
  uint64_t pairs=0,gate=0,disj=0,full=0;
  for(auto const&a:left)for(auto const&b:right){
   ++pairs;
   bool pass=true;
   for(int i:{1,2,4,8,16,31})if(!ok[a.c[i]][b.c[i]]){pass=false;break;}
   if(!pass)continue;++gate;
   if(match(a,b))continue;++disj;
   for(int i=1;i<32;i++)if(!ok[a.c[i]][b.c[i]]){pass=false;break;}
   if(!pass)continue;
   if(++full<=1000){
    out<<s<<" "<<t<<" "<<hex<<a.u<<" "<<a.v<<" "<<b.u<<" "<<b.v<<dec<<endl;
   }
  }
  cerr<<"DONE "<<s<<" "<<t<<" left "<<left.size()<<" right "<<right.size()<<" pairs "<<pairs<<" singleton gate "<<gate<<" color disj "<<disj<<" full cuts "<<full<<endl;
 }
}

#endif
