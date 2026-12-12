#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using G=array<unsigned,14>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void add(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
bool able(const G&A,int x,int y){
 if(pc(A[x])>=7||pc(A[y])>=7)return false;
 auto go=[&](auto&&self,int u,unsigned R,int l)->bool{
  if(l==1)return A[u]>>y&1;
  for(unsigned q=A[u]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),l-1))return true;
  return false;
 };
 return !go(go,x,16383^((1u<<x)|(1u<<y)),7);
}
int main(){
 set<unsigned> F;
 string s;while(cin>>s){
  if(s=="W"){int m;unsigned f;cin>>m>>f;F.insert(f);}
  getline(cin,s);
 }
 int kept=0;
 for(unsigned f:F){
  G A{};for(int i=0;i<7;i++)add(A,i,i+7);
  vector<array<pair<int,int>,3>> B;
  int k=0;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++,k++){
   if(f>>k&1)B.push_back({make_pair(i,j+7),make_pair(j,i+7),make_pair(i+7,j+7)});
   else add(A,i,j);
  }
  auto go=[&](auto&&self,G H,unsigned P)->bool{
   if(!P)return true;
   int best=-1;
   vector<pair<int,int>> O;
   for(unsigned q=P;q;q&=q-1){
    int x=lo(q);
    vector<pair<int,int>> K;
    for(auto[a,b]:B[x])if(able(H,a,b))K.push_back({a,b});
    if(K.empty())return false;
    if(best<0||K.size()<O.size()){
     best=x;O=move(K);
     if(O.size()==1)break;
    }
   }
   for(auto[a,b]:O){G C=H;add(C,a,b);if(self(self,C,P^(1u<<best)))return true;}
   return false;
  };
  bool b=go(go,A,(1u<<B.size())-1);kept+=b;
  cout<<f<<" "<<b<<endl;
 }
 cout<<"total "<<F.size()<<" "<<kept<<endl;
}
