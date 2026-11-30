#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Edge=pair<int,int>;
constexpr int m=6, states=729, q=243;
constexpr array<int,9>pow3{1,3,9,27,81,243,729,2187,6561};
#ifndef AUDIT
vector<vector<Edge>> trees(){
 vector<vector<Edge>> T{{{0,m},{1,m},{2,m}}};
 for(int u=3;u<m;u++){
  vector<vector<Edge>> V;int w=m+u-2;
  for(auto x:T)for(int j=0;j<x.size();j++){
   auto [a,b]=x[j];auto y=x;y[j]={a,w};y.push_back({b,w});y.push_back({u,w});V.push_back(move(y));
  }
  T=move(V);
 }
 return T;
}
#else
// The distinguished observed leaf 0 is attached to the root of a binary
// tree on the other 5 leaves. Each unordered split has its least label on one side.
struct Node {
  int label;
  shared_ptr<Node> l,r;
  explicit Node(int x): label(x){};
  Node(shared_ptr<Node> a,shared_ptr<Node>b):label(-1),l(a),r(b){}
};
vector<vector<Edge>> trees(){
 array<vector<shared_ptr<Node>>,64> memo;
 auto make=[&](auto const&self,int M)->vector<shared_ptr<Node>> const&{
  auto &out=memo[M];
  if(!out.empty())return out;
  if(popcount(unsigned(M))==1)out.push_back(make_shared<Node>(countr_zero(unsigned(M))));
  else {
   int low=M&-M;
   for(int A=M&(M-1);A;A=(A-1)&M)if(A&low){
    int B=M^A;
    for(auto p:self(self,A))for(auto q:self(self,B))out.push_back(make_shared<Node>(p,q));
   }
  }
  return out;
 };
 vector<vector<Edge>> T;
 for(auto node:make(make,62)){
  vector<Edge>E;
  int next=6;
  auto emit=[&](auto const&self,shared_ptr<Node> const&N,int p)->void{
   if(N->label>=0)E.emplace_back(p,N->label);
   else {
    int v=next++;E.emplace_back(p,v);
    self(self,N->l,v);self(self,N->r,v);
   }
  };
  emit(emit,node,0);
  T.push_back(move(E));
 }
 assert(T.size()==105);
 return T;
}
#endif
array<array<int,6>,729> Obs;
array<int,729> code;
using Mass=array<uint16_t,q>;
vector<Mass> mass;
vector<int> den;
vector<int> positive;
vector<vector<int>> nonadj;
uint64_t keycount=0;
struct Ternary{int lo,hi,mask,ones;};
array<Ternary,19683> ternary{};
void tern(){
 for(int t=0;t<19683;t++){
  int q=t,base=1,lo=-1,hi=-1,M=0,Q=0;
  for(int j=0;j<9;j++){
   int b=q%3;q/=3;
   if(b!=0)M|=1<<j;
   if(b==1)Q|=1<<j;
   if(b==2){lo=t-2*base;hi=t-base;}
   base*=3;
  }
  ternary[t]={lo,hi,M,Q};
 }
}
void prep(){
 for(int k=0;k<states;k++){
  int x=k;for(int&i:Obs[k])i=x%3,x/=3;
  int h=Obs[k][0];
  for(int j=1;j<6;j++)code[k]+=((Obs[k][j]-h+3)%3)*pow3[j-1];
 }
 for(auto E:trees()){
  array<vector<int>,4> obs{};
  for(auto[a,b]:E){
   if(a>=6&&b<6)obs[a-6].push_back(b);
   if(b>=6&&a<6)obs[b-6].push_back(a);
  }
  int count=0, M=511;
  for(auto&x:obs)if(x.size()==2&&x[0]>=2&&x[1]>=2){
    ++count; M=(1<<(3+x[0]))|(1<<(3+x[1]));
  }
  if(count>1)continue;
  positive.push_back(M);
  array<int,6> leaf{};
  array<int,4> deg{};
  vector<Edge> tr,wires;
  array<Edge,6>P{};
  for(auto[a,b]:E){
   if(a<6)swap(a,b);
   assert(a>=6);
   int A=(a-6)*3+deg[a-6]++;
   if(b<6){leaf[b]=A;P[b]={a,b};}
   else{tr.emplace_back(A,(b-6)*3+deg[b-6]++);wires.emplace_back(a,b);}
  }
  wires.insert(wires.end(),P.begin(),P.end());
  assert(wires.size()==9);
  vector<int> N;
  for(int i=0;i<9;i++)for(int j=i+1;j<9;j++){
   auto[a,b]=wires[i];auto[c,d]=wires[j];
   if(a!=c&&a!=d&&b!=c&&b!=d)N.push_back((1<<i)|(1<<j));
  }
  nonadj.push_back(N);
  auto start=mass.size();
  mass.resize(start+512);
  for(int k=0;k<512;k++)den.push_back(1<<(3+popcount(unsigned(k))));
#ifndef AUDIT
  array<int,12> port{};
  auto rec=[&](auto const&self,int u)->void{
   if(u<4){
    array<int,3>P={0,1,2};
    do{for(int j=0;j<3;j++)port[3*u+j]=P[j];self(self,u+1);}while(u&&next_permutation(P.begin(),P.end()));
    return;
   }
   int flags=0;
   for(int j=0;j<3;j++)flags|=int(port[tr[j].first]!=port[tr[j].second])<<j;
   for(int k=0;k<states;k++){
    int h=flags;
    for(int j=0;j<6;j++)h|=int(Obs[k][j]!=port[leaf[j]])<<(3+j);
    mass[start+h][code[k]]++;
   }
  };
  rec(rec,0);
#else
  struct Link {int w,e,port,to;};
  vector<Link> D[10];
  for(int i=0;i<9;i++){
   auto[a,b]=wires[i];
   int p=i<3?tr[i].first:leaf[b],q=i<3?tr[i].second:-1;
   D[a].push_back({b,i,p,q});D[b].push_back({a,i,q,p});
  }
  struct Step {int v,e,from,into,l,r;};
  vector<Step>A;
  auto visit=[&](auto const&self,int v,int p,int e,int f,int t)->void{
   if(p>=0){
    vector<int> W;
    for(auto q:D[v])if(q.w!=p)W.push_back(q.port);
    assert(W.size()==(v>=6?2:0));
    A.push_back({v,e,f,t,W.empty()?-1:W[0],W.empty()?-1:W[1]});
   }
   for(auto q:D[v])if(q.w!=p)self(self,q.w,v,q.e,q.port,q.to);
  };
  visit(visit,6,-1,-1,-1,-1);
  assert(A.size()==9);
  array<int,12> ports{};
  ports[0]=0;ports[1]=1;ports[2]=2;
  for(int f=0;f<512;f++){
   auto rec=[&](auto const&self,int i,int w)->void{
    if(i==9){
     mass[start+f][code[w]]++;
     return;
    }
    auto [v,e,from,to,l,r]=A[i];
    int h=ports[from];
    for(int a=0;a<3;a++)if((a!=h)==bool(f>>e&1)){
     if(v<6){self(self,i+1,w+a*pow3[v]);}
     else{
      ports[to]=a;
      for(int b=0;b<3;b++)if(b!=a){
       ports[l]=b;ports[r]=3-a-b;
       self(self,i+1,w);
      }
     }
    }
   };
   rec(rec,0,0);
  }
#endif
  for(int k=0;k<512;k++){
   unsigned total=0;for(int x:mass[start+k])total+=x;
   assert(total==den[start+k]);
  }
 }
 cout<<"restricted six-observed shape count "<<positive.size()<<" distributions "<<mass.size()<<" gauge words "<<q<<endl;
}
vector<Edge> graph;
array<bool,6561> rank_good;
void ranktab(int mode){
 graph.clear();
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)
  if(Edge{a,b}!=Edge{0,1}&&Edge{a,b}!=(mode==0?Edge{2,3}:Edge{0,2}))
   graph.emplace_back(a,b);
 assert(graph.size()==8);
 for(int k=0;k<6561;k++){
  int x=k,r=0;
  array<int,8>B{};
#ifdef AUDIT
  array<bool,256>S{};S[0]=true;
#endif
  for(auto[a,b]:graph){
   int h=x%3+1;x/=3;
   int v=((h<<(2*a))^(h<<(2*b)))&255;
#ifndef AUDIT
   while(v){int j=bit_width(unsigned(v))-1;if(B[j])v^=B[j];else{B[j]=v;r++;break;}}
#else
   auto T=S;for(int i=0;i<256;i++)if(T[i])S[i^v]=true;
#endif
  }
#ifdef AUDIT
  r=all_of(S.begin(),S.end(),[](bool v){return v;})?8:0;
#endif
  rank_good[k]=(r==8);
 }
}
vector<pair<int,int>> choices(int root,int mode){
 vector<pair<int,int>> X;
 for(int z=0;z<3;z++)if(z!=root){
  int x=3-root-z;
  if(mode==0)X.emplace_back(x,z);
  if(mode==1){X.emplace_back(root,z);X.emplace_back(z,z);}
  if(mode==2){X.emplace_back(x,root);X.emplace_back(x,x);}
 }
 return X;
}
using Bad=array<uint64_t,4>;
Bad local(int a,int b,int c,int d,int t,int u){
 vector<int>L;
 for(int j=0;j<8;j++)if(j!=a&&j!=b&&j!=c&&j!=d)L.push_back(j);
 Bad bad{};
 for(int z=0;z<q;z++){
  array<int,6> H{};int y=z;
  for(int i=1;i<6;i++)H[i]=y%3,y/=3;
  int s=0;for(int j=0;j<4;j++)s+=H[j+2]*pow3[L[j]];
  bool fail=true;
  for(auto[x,y]:choices(H[0],t))
   for(auto[w,v]:choices(H[1],u))
    if(rank_good[s+x*pow3[a]+y*pow3[b]+w*pow3[c]+v*pow3[d]])fail=false;
  if(fail)bad[z>>6]|=1ull<<(z&63);
 }
 return bad;
}

int value(Bad const&B){
 vector<int> act;
 for(int q=0;q<4;q++)for(uint64_t x=B[q];x;x&=x-1)act.push_back(64*q+countr_zero(x));
 int hi=0;
 for(size_t b=0;b<positive.size();b++){
  int N[512];
  for(int f=0;f<512;f++){
   size_t g=b*512+f;int z=0;
   for(int v:act)z+=mass[g][v];
   N[f]=z*(4096*512)/den[g];
  }
  int V[19683];
  for(int t=0;t<19683;t++){
   auto [lo,up,M,ones]=ternary[t];
   V[t]=lo<0?N[M]:(V[lo]+V[up])/2;
   if(popcount(unsigned(M))<4||popcount(unsigned(ones))<2)continue;
   if(any_of(nonadj[b].begin(),nonadj[b].end(),[&](int p){
      return (ones&p)==p && (M&positive[b]&~p)!=0;
   }))hi=max(hi,V[t]);
  }
  if(hi==4096*512)break;
 }
 return hi;
}
int main(int argc,char **argv){
 assert(argc==2);
 int mode=atoi(argv[1]);
 prep();tern();
 ranktab(mode);
 map<Bad,int> memo;
 map<int,int> hist;
 int rows=0;
 for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)
 for(int c=a+1;c<8;c++)if(c!=b)
 for(int d=c+1;d<8;d++)if(d!=b)
 for(int u=0;u<3;u++)for(int v=0;v<3;v++){
   Bad B=local(a,b,c,d,u,v);
   if(!memo.contains(B))memo[B]=value(B);
   auto n=memo[B];
   hist[n]++;rows++;
   cout<<"ROW "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<u<<" "<<v<<" "<<n<<'\n';
 }
 cout<<"type "<<mode<<" rows "<<rows<<" exact tables "<<memo.size()<<endl;
 for(auto [n,c]:hist)cout<<n<<" "<<c<<"\n";
}
