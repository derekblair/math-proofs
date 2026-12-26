#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Vec=array<int,32>;
struct Row{ vector<int> points;Vec w; };
int ch(int x){return (popcount(unsigned(x))&1)?-1:1;}
bool ok(int y, int ca, int p, int a, int b, int c){
 for(int t=0;t<4;++t){
  int w=ca+2*(p+ch(t&1)*a+ch(t&2)*b+ch(t&3)*c);
  if(!y&&!t){if(w!=33)return false;}
  else if(w!=-7&&w!=1&&w!=9)return false;
 }
 return true;
}
int main(){
 int A,B,C,n0,p0;uint64_t pairs=0,box=0,hist=0,span7=0;int templates=0;
 while(cin>>A>>B>>C>>n0>>p0&&A){
  templates++;assert(A<=B&&A<=C&&A>=1&&B>=1&&C>=1);
  Vec W0,WA;for(int&x:WA)cin>>x;for(int&x:W0)cin>>x;
  vector<Row> P[3];
  int n[3]={A,B,C};
  for(int k=0;k<3;++k)for(int i=0;i<n[k];++i){
   int d;cin>>d;Row q;q.points.resize(d);
   for(int&x:q.points)cin>>x;
   for(int&x:q.w)cin>>x;
   for(int y=0;y<32;++y){int v=0;for(int x:q.points)v+=ch(x&y);assert(v==q.w[y]);}
   P[k].push_back(q);
  }
  const int G=(C+63)/64, L=9;
  vector<uint64_t>T(32*L*L*G);
  auto get=[&](int y,int a,int b){assert(abs(a)<=4&&abs(b)<=4);return &T[((y*L+a+4)*L+b+4)*G];};
  array<pair<int,int>,31> order{};
  for(int y=1;y<32;++y){
   int mass=0;
   for(int a=-4;a<=4;++a)for(int b=-4;b<=4;++b){
    auto V=get(y,a,b);
    for(int j=0;j<C;++j)if(ok(y,WA[y],W0[y],a,b,P[2][j].w[y])){V[j/64]|=uint64_t(1)<<(j%64);mass++;}
   }
   order[y-1]={mass,y};
  }
  sort(order.begin(),order.end());
  vector<uint64_t> M(G);
  for(const auto& a:P[0])for(const auto& b:P[1]){
   pairs++;fill(M.begin(),M.end(),~uint64_t(0));
   bool go=true;
   for(auto [m,y]:order){
    auto V=get(y,a.w[y],b.w[y]);uint64_t alive=0;
    for(int j=0;j<G;++j)alive|=(M[j]&=V[j]);
    if(!alive){go=false;break;}
   }
   if(!go)continue;
   for(int g=0;g<G;++g)for(uint64_t v=M[g];v;v&=v-1){
    auto& c=P[2][64*g+countr_zero(v)];
    vector<int> S;int u=0;vector<int> minima;
    for(int y=0;y<32;++y){
     assert(ok(y,WA[y],W0[y],a.w[y],b.w[y],c.w[y]));
     for(int t=0;t<4;++t){
      int w=WA[y]+2*(W0[y]+ch(t&1)*a.w[y]+ch(t&2)*b.w[y]+ch(t&3)*c.w[y]);
      if(w==9)minima.push_back(32*t+y);
      u+=(w==1);
     }
    }
    box++;
    if(minima.size()!=42||u!=39)continue;
    hist++;vector<int> R{0};bool seen[128]{};seen[0]=true;
    for(int x:minima)if(!seen[x]){
     const int n=R.size();for(int j=0;j<n;++j){seen[R[j]^x]=true;R.push_back(R[j]^x);}
    }
    if(R.size()!=128)continue;
    if(++span7<=8){
     cout<<"live";
     if(n0)cout<<' '<<p0;
     for(int x:a.points)cout<<' '<<32+x;
     for(int x:b.points)cout<<' '<<64+x;
     for(int x:c.points)cout<<' '<<96+x;
     cout<<'\n';
    }
   }
  }
 }
 cout<<"terminal "<<templates<<" templates "<<pairs<<" pairs "<<box<<" box "<<hist<<" histogram "<<span7<<" span7\n";
}
