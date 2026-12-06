#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using W=__uint128_t;
using D=array<int,3>;
using K=array<int,44>;
int low(W n){return (uint64_t)n?__builtin_ctzll((uint64_t)n):64+__builtin_ctzll(n>>64);}
W bit(int i){return (W)1<<i;}
int pop(W n){return __builtin_popcountll((uint64_t)n)+__builtin_popcountll(n>>64);}
struct Packet{W cross;D left;array<uint64_t,3> pairs;};
using Aux=array<Packet,9>;
struct Net{array<int,12> R;int omit;};
map<array<int,9>,Net> allowed;
array<D,81>T;
array<vector<int>,9>tag;
array<vector<Packet>,512> pool;
array<uint64_t,512> pairMask;
map<K,map<int,vector<Aux>>> charts;
Aux choice;
uint64_t covercount=0,aligned=0,steps=0,triples=0,noncon=0,quads=0;
map<pair<int,int>,int> types;
set<array<int,36>> positive_sts;
void build(int todo,int roles,D used,W arr){
 if(!todo){
   D m{511^used[0],511^used[1],511^used[2]};
   pool[roles].push_back({arr,m,{pairMask[m[0]],pairMask[m[1]],pairMask[m[2]]}});
   return;
 }
 int q=countr_zero((unsigned)todo);
 for(int j:tag[q]){
   int color=j/9;
   if(roles>>color&1)continue;
   auto x=T[j];
   if((used[0]>>x[0]&1)||(used[1]>>x[1]&1)||(used[2]>>x[2]&1))continue;
   D z{used[0]|1<<x[0],used[1]|1<<x[1],used[2]|1<<x[2]};
   build(todo^(1<<q),roles|(1<<color),z,arr|bit(j));
 }
}
void reconstruct(int roles){
 ++covercount;
 array<const Net*,3> N;
 array<array<int,512>,3> index{};
 for(int f=0;f<3;f++){
  array<int,9> row;
  for(int j=0;j<9;j++)row[j]=choice[j].left[f];
  sort(row.begin(),row.end());
  auto z=allowed.find(row);
  if(z==allowed.end())return;
  N[f]=&z->second;
  for(int j=0;j<12;j++)index[f][N[f]->R[j]]=j/3;
 }
 int omit=N[0]->omit;
 array<int,4> p{0,1,2,3};
 do{
  if(p[N[1]->omit]!=omit)continue;
  array<int,4> q{0,1,2,3};
  do{
   if(q[N[2]->omit]!=omit)continue;
   bool good=true;
   for(auto &x:choice){
    int a=index[0][x.left[0]],b=p[index[1][x.left[1]]],c=q[index[2][x.left[2]]];
    if(a==b||a==c||b==c){good=false;break;}
   }
   if(!good)continue;
   K H;
   for(int f=0;f<3;f++)copy(N[f]->R.begin(),N[f]->R.end(),H.begin()+12*f);
   copy(p.begin(),p.end(),H.begin()+36);
   copy(q.begin(),q.end(),H.begin()+40);
   charts[H][(511^roles)|(1<<(9+omit))].push_back(choice);
   ++aligned;
  }while(next_permutation(q.begin(),q.end()));
 }while(next_permutation(p.begin(),p.end()));
}
void covers(int roles,W remaining,array<uint64_t,3> used, const array<vector<const Packet*>,81>& columns,int depth) {
 ++steps;
 if(!remaining){assert(depth==9);reconstruct(roles);return;}
 // Select a least-uncovered block, independent of minimum-live-column finder.
 int c=low(remaining);
 for(auto x:columns[c]){
  if((remaining&x->cross)!=x->cross)continue;
  if((used[0]&x->pairs[0])||(used[1]&x->pairs[1])||(used[2]&x->pairs[2]))continue;
  choice[depth]=*x;
  covers(roles,remaining^x->cross,{used[0]|x->pairs[0],used[1]|x->pairs[1],used[2]|x->pairs[2]},columns,depth+1);
 }
}
bool compatible(const Aux& X,const Aux& Y){
 for(auto x:X)for(auto y:Y){
  int n=pop(x.cross&y.cross);
  n+=(x.left[0]==y.left[0])+(x.left[1]==y.left[1])+(x.left[2]==y.left[2]);
  if(n>=2)return false;
 }
 return true;
}
int cc(const K& h,int m){
 array<unsigned,27> A{};
 auto add=[&](unsigned b){
  for(auto p=b;p;p&=p-1)A[countr_zero(p)]|=b;
 };
 for(int i=0;i<81;i++)if(m>>(i/9)&1)add((1<<T[i][0])|(1<<(9+T[i][1]))|(1<<(18+T[i][2])));
 int j=countr_zero((unsigned)(m>>9));
 array<int,3> r{j,0,0};
 for(int i=0;i<4;i++){
  if(h[36+i]==j)r[1]=i;
  if(h[40+i]==j)r[2]=i;
 }
 for(int g=0;g<3;g++)for(int i=0;i<3;i++)add(h[12*g+3*r[g]+i]<<(9*g));
 int ret=0;unsigned left=(1<<27)-1;
 while(left){
  unsigned p=left&-left,Q=p;
  while(Q){
   int i=countr_zero(Q);Q&=Q-1;
   unsigned r=A[i]&~p;p|=r;Q|=r;
  }
  left^=p;ret=max(ret,popcount(p));
 }
 return ret;
}
int main(int argc,char**argv){
 assert(argc==2);
 ifstream f("netslookup.txt");assert(f);
 for(int j=0;j<3360;j++){
  array<int,9> row;Net N;
  for(int&x:row)f>>x;
  for(int&x:N.R)f>>x;
  f>>N.omit;assert(allowed.emplace(row,N).second);
 }
 assert(bool(f));
 ifstream in(argv[1]);assert(in);
 for(int j=0;j<81;j++){
  int a;in>>a;assert(a>=0&&a<9);tag[a].push_back(j);
  for(int&x:T[j])in>>x;
 }
 assert(bool(in));
 int u=0;
 for(int a=0;a<9;a++)for(int b=a+1;b<9;b++,u++)
  for(int m=0;m<512;m++)if((m&(1<<a))&&(m&(1<<b)))pairMask[m]|=uint64_t(1)<<u;
 for(int q=0;q<512;q++)if(popcount((unsigned)q)==6)build(q,0,{0,0,0},0);
 for(int m=0;m<512;m++)if(!pool[m].empty()){
  array<vector<const Packet*>,81> C;
  for(const Packet& p:pool[m])for(W w=p.cross;w;w&=w-1)C[low(w)].push_back(&p);
  W R=0;bool active=true;
  for(int i=0;i<81;i++)if(m>>(i/9)&1){R|=bit(i);active&=!C[i].empty();}
  if(active)covers(m,R,{0,0,0},C,0);
 }
 for(auto &[k,G]:charts){
  for(auto a=G.begin();a!=G.end();++a)
   for(auto b=next(a);b!=G.end();++b){
    if(popcount((unsigned)(a->first&b->first))!=1)continue;
    for(auto &X:a->second)for(auto &Y:b->second){
     if(!compatible(X,Y))continue;
     ++triples;
     array<int,36> local;copy(k.begin(),k.begin()+36,local.begin());
     for(int f=0;f<3;f++)sort(local.begin()+12*f,local.begin()+12*(f+1));
     positive_sts.insert(local);
     if(!(a->first&b->first&7680))++noncon;
     int p=cc(k,a->first),q=cc(k,b->first);
     types[{min(p,q),max(p,q)}]++;
     for(auto c=next(b);c!=G.end();++c){
      if(popcount((unsigned)(a->first&c->first))!=1||popcount((unsigned)(b->first&c->first))!=1)continue;
      for(auto &Z:c->second)if(compatible(X,Z)&&compatible(Y,Z))++quads;
     }
    }
   }
 }
 for(auto L:positive_sts){cout<<"SUBSTRATE";for(auto t:L)cout<<" "<<t;cout<<"\n";}
 for(auto [q,c]:types)cout<<"PROFILE "<<q.first<<" "<<q.second<<" "<<c<<"\n";
 cout<<"TOTAL "<<triples<<" "<<noncon<<" "<<quads<<" "<<aligned<<" "<<steps<<"\n";
}
