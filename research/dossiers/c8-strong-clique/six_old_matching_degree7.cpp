#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,15>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void add(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
bool able(const G&A,int x,int y,int n){
 if(pc(A[x])>=7||pc(A[y])>=7)return false;
 auto go=[&](auto&&self,int u,unsigned R,int l)->bool{
  if(l==1)return A[u]>>y&1;
  for(unsigned q=A[u]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),l-1))return true;
  return false;
 };
 return !go(go,x,((1u<<n)-1)^((1u<<x)|(1u<<y)),7);
}
int main(int argc,char**argv){
 bool tri=argc==1||atoi(argv[1])==3;
 set<unsigned> F;string s;
 while(cin>>s){
  if(s=="W"){int a,b,c;unsigned f;cin>>a>>b>>c>>f;F.insert(f);}
  getline(cin,s);
 }
 unsigned bit[6][6]{};
 int j=0;for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)bit[x][y]=bit[y][x]=1u<<j++;
 set<unsigned> done;
 int kept=0;
 for(unsigned f:F)if(!done.count(f)){
  array<int,6> p{0,1,2,3,4,5};
  do{
   unsigned q=0;
   for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if(f&bit[x][y])q|=bit[p[x]][p[y]];
   done.insert(q);
  }while(next_permutation(p.begin(),p.end()));
  bool found=false;
  for(int special=-1;special<(tri?6:0)&&!found;special++){
   int n=tri?9:6;
   G A{};
   for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if(f&bit[x][y])add(A,x,y);
   vector<pair<int,int>> H; if(tri){add(A,6,7);add(A,6,8);add(A,7,8);H.emplace_back(6,7);}
   for(int x=0;x<6;x++){int y=x==special?8:n++;add(A,x,y);H.emplace_back(x,y);}
   vector<vector<pair<int,int>>> B;
   for(int i=0;i<int(H.size());i++)for(int j=i+1;j<int(H.size());j++){
    vector<pair<int,int>> V;bool covered=false;
    for(int x:{H[i].first,H[i].second})for(int y:{H[j].first,H[j].second}){
     if(A[x]>>y&1)covered=true;
     else if(x>=6||y>=6)V.emplace_back(x,y);
    }
    if(!covered)B.push_back(move(V));
   }
   auto go=[&](auto&&self,G L,unsigned P)->bool{
    if(!P)return true;
    int best=-1;vector<pair<int,int>> O;
    for(unsigned q=P;q;q&=q-1){
     int x=lo(q);vector<pair<int,int>> K;
     for(auto[a,b]:B[x])if(able(L,a,b,n))K.emplace_back(a,b);
     if(K.empty())return false;
     if(best<0||K.size()<O.size()){best=x;O=move(K);if(O.size()==1)break;}
    }
    for(auto[a,b]:O){G C=L;add(C,a,b);if(self(self,C,P^(1u<<best)))return true;}
    return false;
   };
   found=go(go,A,(1u<<B.size())-1);
  }
  kept+=found;cout<<f<<" "<<found<<endl;
 }
 cout<<"total "<<F.size()<<" "<<kept<<endl;
}
