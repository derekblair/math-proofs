#include <bits/stdc++.h>
using namespace std;
using M=uint32_t;using R=array<M,7>;
int cut,ids[6][6];array<pair<int,int>,16> pairs;
using P=array<int,6>;
std::vector<P> perms;
vector<array<int,17>> maps;
static constexpr int top=16; // certificate of two distinct nonzero path pairs
bool success(M v){return v>>top&1;}
M best(M v){if(success(v))return 1U<<top;if(v&~1U)return v&~1U;return v;}
int add(int a,int b){if(!a||a==b)return b;if(!b)return a;return top;}
M product(M x,M y,int z=0){
 M o=0;if(!x||!y)return o;
 if(success(x)||success(y))return 1U<<top;
 for(M a=x;a;a&=a-1)for(M b=y;b;b&=b-1){
  o|=1U<<add(add(countr_zero(a),countr_zero(b)),z);
  if(success(o))return 1U<<top;
 }
 return best(o);
}
int support(R const&a){int s=0;for(int i=0;i<6;i++)if(a[i])s|=1<<i;return s;}
pair<bool,bool> ok(R const&a){
 bool O=false;for(int i=0;i<6;i++)if(success(a[i]))O=true;
 return {success(a[6]),O};
}
R branch(R const&a,R const&b){
 R z{};
 for(int x=0;x<6;x++)if(a[x])for(int y=0;y<6;y++)if(b[y]){
  z[6]|=product(a[x],b[y],ids[x][y]);
  if(success(z[6]))break;
 }
 z[6]=best(z[6]);
 for(int i=0;i<6;i++)z[i]=best(product(a[i],b[6])|product(b[i],a[6]));
 return z;
}
struct Row{R v;vector<R>orb;};
vector<Row> N,O;
set<R> anyN,anyO;
void push(vector<Row>&a,set<R>&hit,R const&x){
 if(hit.contains(x))return;
 set<R> orbit;
 for(int j=0;j<perms.size();j++){
  auto &p=perms[j];auto &m=maps[j];R y{};
  for(int k=0;k<7;k++){
   for(M t=x[k];t;t&=t-1)y[k==6?6:p[k]]|=1U<<m[countr_zero(t)];
  }
  orbit.insert(y);
 }
 for(auto const&y:orbit)hit.insert(y);
 a.push_back({*orbit.begin(),{orbit.begin(),orbit.end()}});
}
int main(int argc,char**argv){
 assert(argc==3);cut=stoi(argv[1]);uint64_t budget=stoull(argv[2]),n=0;
 int s=cut?2:1;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  int d=(!(cut)||((i<cut)!=(j<cut)))?s++:1;
  ids[j][i]=ids[i][j]=d;if(d>1)pairs[d]={i,j};
 }assert(s<=16);
 P p{};iota(p.begin(),p.end(),0);do{
  bool yes=true;for(int i=0;i<6;i++)if((i<cut)!=(p[i]<cut))yes=false;
  if(!yes)continue;
  perms.push_back(p);array<int,17> m{};m[top]=top;m[1]=1;
  for(int i=cut?2:1;i<16;i++)if(pairs[i].first!=pairs[i].second){auto [x,y]=pairs[i];m[i]=ids[p[x]][p[y]];}
  maps.push_back(m);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<6;i++){R x{};x[6]=x[i]=1;push(N,anyN,x);push(O,anyO,x);}
 for(int i=0;i<N.size();i++){
  R a=N[i].v;
  for(int j=0;j<=i;j++){
   auto orbit=N[j].orb;
   for(auto const&b:orbit){
    if(n++>=budget){cout<<"UNKNOWN "<<n<<" both-fail "<<N.size()<<" open-fail "<<O.size()<<endl;return 3;}
    R z=branch(a,b);auto [C,V]=ok(z);
    if(!V)push(O,anyO,z);
    if(!C&&!V)push(N,anyN,z);
   }
  }
 }
 int ns=0,os=0;array<int,7>A{},B{};
 for(auto&r:N){int n=popcount(unsigned(support(r.v)));A[n]++;ns=max(ns,n);}
 for(auto&r:O){int n=popcount(unsigned(support(r.v)));B[n]++;os=max(os,n);}
 cout<<"closed physical failure-cone N "<<N.size()<<"/"<<anyN.size()<<" O "<<O.size()<<"/"<<anyO.size()<<", max sizes "<<ns<<"/"<<os<<" after "<<n<<" joins"<<endl;
 for(int i=1;i<=6;i++)cout<<i<<":"<<A[i]<<"/"<<B[i]<<" ";cout<<endl;
 uint64_t terminal=0;int largest=0;int four=0;
 for(auto [f,rows]:{pair{"N",&N},pair{"O",&O}}){
  ofstream out(string(f)+to_string(cut)+".out");
  for(auto const&r:*rows){for(M z:r.v)out<<hex<<z<<" ";out<<dec<<r.orb.size()<<"\n";}
 }
 for(int i=0;i<O.size();i++)for(int j=0;j<=i;j++)for(auto &b:O[j].orb){
  int s=support(O[i].v)|support(b);
  if(popcount(unsigned(s))<4)continue;
  R z=branch(O[i].v,b);auto[C,V]=ok(z);terminal++;
  if(!C){
    largest=max(largest,popcount(unsigned(s)));
    if(cut==0&&popcount(unsigned(s))==4){
      ++four;
      int p=support(O[i].v),q=support(b);
      assert(!(p&q)&&popcount(unsigned(p))==2&&popcount(unsigned(q))==2);
    }
  }
  if(largest==6){cout<<"FOUND full failure closed, i/j "<<i<<" "<<j<<endl;return 42;}
 }
 cout<<"COMPLETE largest possible closed failure support "<<largest<<" exact terminal probes "<<terminal<<" support4 2+2 controls "<<four<<endl;
}
