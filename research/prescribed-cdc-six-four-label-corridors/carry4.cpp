#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using Mask=array<U,6>;using P=array<int,4>;
struct State{Mask a;int run,last; bool operator==(State const&)const=default;};
struct Hash{size_t operator()(State const&x)const{size_t h=x.last+11*x.run;for(U y:x.a)h=(h<<3)^(h>>61)^(y*0x9E3779B97F4A7C15ULL);return h;}};
constexpr P I{0,1,2,3},L{0,2,1,3},R{0,3,1,2},T{0,1,3,2};
vector<P> Pset;
U table[6][8][256];
int C[6][6], lr[2];
U perm(U x,int p){U z=0;for(int i=0;i<8;i++)z|=table[p][i][(x>>(8*i))&255];return z;}
U shift(U a,int s){
 if(s&1)a=((a&0x5555555555555555ULL)<<1)|((a&0xAAAAAAAAAAAAAAAAULL)>>1);
 if(s&2)a=((a&0x3333333333333333ULL)<<2)|((a&0xCCCCCCCCCCCCCCCCULL)>>2);
 if(s&4)a=((a&0x0F0F0F0F0F0F0F0FULL)<<4)|((a&0xF0F0F0F0F0F0F0F0ULL)>>4);
 if(s&8)a=((a&0x00FF00FF00FF00FFULL)<<8)|((a&0xFF00FF00FF00FF00ULL)>>8);
 if(s&16)a=((a&0x0000FFFF0000FFFFULL)<<16)|((a&0xFFFF0000FFFF0000ULL)>>16);
 if(s&32)a=(a<<32)|(a>>32);return a;
}
int pal(int v,P const&p){int a=0;for(int j=0;j<3;j++)a|=p[v>>(2*j)&3]<<(2*j);return a;}
int code(P const&p){return find(Pset.begin(),Pset.end(),p)-Pset.begin();}
P pro(P p,P q){P v;for(int i=0;i<4;i++)v[i]=p[q[i]];return v;}
int token(int i,int j,int c){return (i?c<<(2*(i-1)):0)^(j?c<<(2*(j-1)):0);}
bool rich(Mask const&a){
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
  int d=token(i,j,1);bool b=true;
  for(U x:a)if(shift(x,d)!=x||shift(x,2*d)!=x){b=false;break;}
  if(b)return true;
 }
 return false;
}
vector<vector<int>> triple(){
 vector<unsigned> Q={1U,2U,16U};set<unsigned> seen(Q.begin(),Q.end());
 for(int i=0;i<Q.size();i++)for(int j=0;j<=i;j++){
  unsigned X=0;
  for(int a=0;a<16;a++)if(Q[i]>>a&1)for(int b=0;b<16;b++)if(Q[j]>>b&1){
   X|=1U<<(pal(a,L)^pal(b,R));X|=1U<<(pal(a,R)^pal(b,L));
  }
  bool rich=false;
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
   int d=token(i,j,1);bool all=true;
   for(int a=0;a<16;a++)if((X>>a&1)&&(!(X>>(a^d)&1)||!(X>>(a^(2*d))&1))){all=false;break;}
   rich|=all;
  }
  if(!rich&&seen.insert(X).second)Q.push_back(X);
 }
 assert(Q.size()==70);
 vector<vector<int>> result;
 for(auto X:Q){vector<int> r;for(int a=0;a<16;a++)if(X>>a&1)r.push_back(a);result.push_back(r);}
 return result;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 string mode=argv[1];
 P p=I;do Pset.push_back(p);while(next_permutation(p.begin()+1,p.end()));
 for(int p=0;p<6;p++)for(int q=0;q<6;q++)C[p][q]=code(pro(Pset[p],Pset[q]));
 for(int p=0;p<6;p++)for(int i=0;i<8;i++)for(int a=1;a<256;a++)
  table[p][i][a]=table[p][i][a&(a-1)]|(1ULL<<pal(8*i+__builtin_ctz(a),Pset[p]));
 lr[0]=code(L);lr[1]=code(R);
 vector<array<vector<int>,2>> Q;
 vector<bool> mono;
 auto input=[&](vector<int> const& u){
  array<vector<int>,2> q;for(int t:u){q[0].push_back(pal(t,R));q[1].push_back(pal(t,L));}
  Q.push_back(q);mono.push_back(u.size()==1);
 };
 if(mode=="22")
  for(auto [i,j]:{pair{0,1},pair{2,3}})for(int u:{1,2,12,13,14}){
   vector<int> r;
   for(int c=0;c<4;c++)if((u>>c)&1)r.push_back(token(0,i,1)^token(i,j,c));
   input(r);
  }
 else if(mode=="31"){
  for(auto const& r:triple())input(r);
  input({token(0,3,1)});
 } else return 3;
 Mask init{};init[code(I)]=init[code(T)]=1;
 unordered_set<State,Hash>S{{init,0,-1}};
 for(int j=0;j<50&&!S.empty();j++){
  unordered_set<State,Hash>N;
  for(auto const& row:S){
   array<Mask,2> moved{};
   for(int n=0;n<2;n++)for(int k=0;k<6;k++)moved[n][C[lr[n]][k]]=perm(row.a[k],lr[n]);
   for(int i=0;i<Q.size();i++){
    int run=mono[i]?(row.last==i?row.run+1:1):0;if(run>2)continue;
    Mask y{};
    for(int n=0;n<2;n++)for(int d:Q[i][n])for(int p=0;p<6;p++)y[p]|=shift(moved[n][p],d);
    if(rich(y)||(!mono[i]&&row.a==y))continue;
    N.insert({y,run,run?i:-1});
   }
  }
  S=move(N);cout<<j+1<<" "<<S.size()<<endl;
  if(S.size()>2000000)return 4;
 }
}
