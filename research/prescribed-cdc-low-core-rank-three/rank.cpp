#include <bits/stdc++.h>
using namespace std;
using M=__uint128_t;
using R=array<M,7>;
struct S{R v; int d; auto operator<=>(S const&)const=default;};
int pairid[6][6],pc[82], tab[82][82],top;
int rank_close(int m,int &cl){
 int p[6];iota(p,p+6,0);
 auto q=[&](int i){while(i!=p[i])i=p[i];return i;};
 int n=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(m>>pairid[a][b]&1){int i=q(a),j=q(b);if(i!=j){p[i]=j;n++;}}
 cl=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(q(a)==q(b))cl|=1<<pairid[a][b];
 return n;
}
vector<array<int,6>> perms;
vector<array<int,82>> maps;
vector<array<int,64>> dmaps;
int rankk;
map<int,int> atom;
int idx(M x){uint64_t lo=x;return lo?countr_zero(lo):64+countr_zero((uint64_t)(x>>64));}
M bit(int x){return M(1)<<x;}
bool ok(M t){return t&bit(top);}
M product(M x,M y,int z){if(!x||!y)return 0;if(ok(x)||ok(y))return bit(top);
 M u=0;
 for(M a=x;a;a&=a-1)for(M b=y;b;b&=b-1){
  int k=tab[tab[idx(a)][idx(b)]][z];
  if(k==top)return bit(top);u|=bit(k);
 }
 return u;
}
M prune(M m){
 if(ok(m))return bit(top);
 if(m&~M(1))m&=~M(1);
 M a=m&~((M(1)<<16)-1),b=m&((M(1)<<16)-1);
 for(;b;b&=b-1)for(M x=a;x;x&=x-1)if((pc[idx(x)]&pc[idx(b)])==pc[idx(b)]){m^=b&-b;break;}
 return m;
}
int support(R const&r){int s=0;for(int i=0;i<6;i++)if(r[i])s|=1<<i;return s;}
bool openok(R const&r){return any_of(r.begin(),r.begin()+6,ok);}
bool closeok(R const&r){return ok(r[6]);}
S join(S const&a,S const&b){
 R z{};int sa=support(a.v),sb=support(b.v);
 for(int x=0;x<6&&!ok(z[6]);x++)if(a.v[x])for(int y=0;y<6&&!ok(z[6]);y++)if(b.v[y]){
  int c=x==y?0:atom[1<<pairid[x][y]];
  z[6]|=product(a.v[x],b.v[y],c);
 }
 z[6]=prune(z[6]);
 for(int i=0;i<6;i++)z[i]=prune(product(a.v[i],b.v[6],0)|product(b.v[i],a.v[6],0));
 return {z, popcount(unsigned(sa|sb))==1?0:(a.d|b.d|(sa&sb))};
}
vector<S> N,O;
vector<vector<S>> Norb,Oorb;
set<S> Nseen,Oseen;
void push(vector<S>&f,vector<vector<S>>&fo,set<S>&seen,S const&s){
 if(seen.contains(s))return;
 set<S> orbit;
 for(int j=0;j<perms.size();j++){
  auto &p=perms[j];auto&m=maps[j];R z{};
  for(int k=0;k<7;k++)for(M t=s.v[k];t;t&=t-1)z[k==6?6:p[k]]|=bit(m[idx(t)]);
  orbit.insert({z,dmaps[j][s.d]});
 }
 for(auto const&x:orbit)seen.insert(x);
 f.push_back(*orbit.begin());fo.emplace_back(orbit.begin(),orbit.end());
}
int main(int argc,char **argv){
 rankk=3;uint64_t lim=argc>1?stoull(argv[1]):10000000, q=0;int n=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)pairid[a][b]=pairid[b][a]=n++;
 int t=0;
 for(int k=0;k<rankk;k++)for(int m=0;m<(1<<15);m++){int cl; if(rank_close(m,cl)==k&&cl==m){pc[t]=m;atom[m]=t++;}}
 top=t;assert(top==81);
 for(int i=0;i<=top;i++)for(int j=0;j<=top;j++){
  int c;tab[i][j]=(i==top||j==top||rank_close(pc[i]|pc[j],c)>=rankk)?top:atom.at(c);
 }
 array<int,6> p;iota(p.begin(),p.end(),0);do{
  perms.push_back(p);array<int,82> m{};m[top]=top;
  for(int i=0;i<top;i++){int c=0;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(pc[i]>>pairid[a][b]&1)c|=1<<pairid[p[a]][p[b]];
   m[i]=atom.at(c);
  }
  maps.push_back(m);
  array<int,64>d{};for(int k=0;k<64;k++)for(int a=0;a<6;a++)if(k>>a&1)d[k]|=1<<p[a];dmaps.push_back(d);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<6;i++){R a{};a[i]=a[6]=1;push(N,Norb,Nseen,{a,0});push(O,Oorb,Oseen,{a,0});}
 for(int i=0;i<N.size();i++){
  S a=N[i];
  if(i%20==0)cerr<<"N "<<i<<"/"<<N.size()<<" O "<<O.size()<<" operations "<<q<<endl;
  for(int j=0;j<=i;j++){
   auto orb=Norb[j];
   for(auto const&b:orb){
    if(q++>=lim){cout<<"UNKNOWN: N "<<i<<"/"<<N.size()<<" O "<<O.size()<<" operations "<<q<<endl;return 3;}
    S z=join(a,b);
    if(!openok(z.v)){
     push(O,Oorb,Oseen,z);
     if(!closeok(z.v))push(N,Norb,Nseen,z);
    }
   }
  }
 }
 cerr<<"FINISHED N/O "<<N.size()<<" "<<O.size()<<" operations "<<q<<endl;
 int failures=0;
 for(int i=0;i<O.size();i++)for(int j=0;j<=i;j++)for(auto const&b:Oorb[j]){
  int a=support(O[i].v),bb=support(b.v);
  if((a|bb)!=63||popcount(unsigned(O[i].d|b.d|(a&bb)))<2)continue;
  if(q++>=lim){cout<<"UNKNOWN terminal "<<i<<" "<<q<<endl;return 3;}
  S z=join(O[i],b);
  if(!closeok(z.v)){cout<<"FAILURE "<<i<<"/"<<j<<" d "<<z.d<<endl;return 42;}
 }
 cout<<"VERIFIED initial rank-three failure excludes two dirty labels: "<<q<<endl;
}
