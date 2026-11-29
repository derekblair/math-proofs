#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,17>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
struct Row{int c;G A;};
vector<Row> read(const char*name,int n){
 ifstream f(name);string x;vector<Row>a;
 while(f>>x){
  if(x!="FC"){getline(f,x);continue;}
  Row r{};if(!(f>>r.c))break;
  for(int i=0;i<n;i++)f>>r.A[i];
  if(all_of(r.A.begin(),r.A.begin()+n,[](unsigned q){return pc(q)<=7;}))a.push_back(r);
 }
 return a;
}
bool add(G&A,int n,unsigned N){
 if(pc(N)>7)return false;
 for(unsigned q=N;q;q&=q-1)if(pc(A[lo(q)])>=7)return false;
 A[n]=N;for(unsigned q=N;q;q&=q-1)A[lo(q)]|=1u<<n;
 if(n<7)return true;
 auto dfs=[&](auto&&self,int x,unsigned R,int d)->bool{
  if(d==7)return A[x]>>n&1;
  for(unsigned q=A[x]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),d+1))return true;
  return false;
 };
 return !dfs(dfs,n,(1u<<n)-1,0);
}
int main(int argc,char**argv){
 int n=atoi(argv[1]),m=atoi(argv[2]),floor=atoi(argv[3]),maxA=atoi(argv[6]),maxB=atoi(argv[7]);
 auto AA=read(argv[4],n),BB=read(argv[5],m);
 unsigned all=(1u<<n)-1;
 long tests=0,live=0;
 for(int index=0;index<int(AA.size());index++){
  auto [c,A]=AA[index];if(c>maxA)continue;
  vector<unsigned> cand;vector<char> cover(1u<<n);
  for(unsigned s=0;s<=all;s++){
   unsigned R=all^s;bool ok=true;
   for(unsigned q=R;q;q&=q-1)if(A[lo(q)]&R){ok=false;break;}
   cover[s]=ok;
   if(pc(s)<=7){G C=A;if(add(C,n,s))cand.push_back(s);}
  }
  for(int j=0;j<int(BB.size());j++){
   if(n==m && string(argv[4])==argv[5]&&j<index)continue;
   auto [d,B0]=BB[j];if(d>maxB||c+d<floor)continue;
   tests++;
   vector<int> p(m);iota(p.begin(),p.end(),0);
   sort(p.begin(),p.end(),[&](int x,int y){return pc(B0[x])>pc(B0[y]);});
   G B{};for(int u=0;u<m;u++)for(int v=0;v<m;v++)if(B0[p[u]]>>p[v]&1)B[u]|=1u<<v;
   unsigned masks[17]{};
   auto go=[&](auto&&self,G C,int x)->bool{
    if(x==m)return true;
    unsigned N0=(B[x]&((1u<<x)-1))<<n;
    const int rem=7-pc(B[x]);
    for(unsigned S:cand)if(pc(S)<=rem){
     bool ok=true;
     for(unsigned q=B[x]&((1u<<x)-1);q;q&=q-1)
      if(!cover[S|masks[lo(q)]]){ok=false;break;}
     if(!ok)continue;
     G D=C;if(!add(D,n+x,S|N0))continue;
     masks[x]=S;if(self(self,D,x+1))return true;
    }
    return false;
   };
   if(go(go,A,0)){
    live++;cout<<"W "<<n<<" "<<m<<" "<<index<<" "<<j<<" "<<c<<" "<<d<<endl;
   }
  }
 }
 cout<<"total "<<n<<" "<<m<<" "<<floor<<" "<<tests<<" "<<live<<endl;
}
