// Independent exact geometry checker: rooted leaf-set splits, explicit tuple-wise
// bottom-up flag tables, and literal union over avoiding assignments.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
using namespace std;
struct Node{int tag;shared_ptr<Node> L,R;};
using Ptr=shared_ptr<Node>;
vector<Ptr> shapes(int S){
 if(popcount(unsigned(S))==1)return {make_shared<Node>(Node{countr_zero(unsigned(S)),{}, {}})};
 int low=S&-S;
 vector<Ptr> v;
 for(int A=(S-1)&S;A;A=(A-1)&S){
  if(!(A&low))continue;
  for(auto a:shapes(A))for(auto b:shapes(S^A))v.push_back(make_shared<Node>(Node{-1,a,b}));
 }
 return v;
}
struct Packed {
 array<vector<int>,4> ways;
 int stem;
};
Packed work(Ptr t,array<int,7>const&L,int &N){
 int bit=N++;
 Packed R{{},bit};
 if(t->tag>=0){R.ways[L[t->tag]].push_back(0);return R;}
 auto X=work(t->L,L,N),Y=work(t->R,L,N);
 for(int incoming=1;incoming<=3;incoming++){
  auto &out=R.ways[incoming];
  for(int a=1;a<=3;a++)if(a!=incoming){
   int b=a^incoming;
   for(int u=1;u<=3;u++)for(int v=1;v<=3;v++){
    int flags=(int(a!=u)<<X.stem)|(int(b!=v)<<Y.stem);
    for(int s:X.ways[u])for(int z:Y.ways[v])out.push_back(flags|s|z);
   }
  }
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
 }
 return R;
}
bool prove(int m,string const&bits){
 vector<array<int,7>> ok;
 int p=1;for(int i=0;i<m;i++)p*=3;
 assert(bits.size()==p&&m<=7);
 for(int i=0;i<p;i++)if(bits[i]=='1'){
  array<int,7> X{};int n=i;
  for(int j=0;j<m;j++)X[j]=1+n%3,n/=3;
  ok.push_back(X);
 }
 if(m<2)return !ok.empty();
 if(m==2)return any_of(ok.begin(),ok.end(),[](auto x){return x[0]!=x[1];});
 for(auto T:shapes(((1<<m)-1)^1)){
  int n=1<<(2*m-3);
  vector<bool> allowed(n,false);int left=n;
  // Do not rely on optimizing by palette in the primary evaluator.
  for(auto L:ok){
   int N=0;
   auto S=work(T,L,N);
   assert(N==2*m-3);
   for(int i=1;i<=3;i++){
    for(int w:S.ways[i]){
     w|=int(i!=L[0])<<S.stem;
     if(!allowed[w]){allowed[w]=true;--left;}
    }
   }
   if(!left)break;
  }
  if(left)return false;
 }
 return true;
}
int main(int argc,char**argv){
 assert(argc==2);
 ifstream ck(argv[1]);string B;int m,n=0;array<int,8>C{};
 while(ck>>m>>B){assert(prove(m,B));++n;++C[m];}
 assert(n>0);
 cout<<"independent exact support certificates "<<n<<" dimensions";
 for(int j=0;j<=7;j++)if(C[j])cout<<" "<<j<<":"<<C[j];
 cout<<endl;
}
