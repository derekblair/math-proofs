#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,17>;
using E=pair<int,int>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void edge(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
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
 int old=atoi(argv[1]),j=atoi(argv[2]),q=atoi(argv[3]),C=atoi(argv[4]);
 ifstream in(argv[5]); string s;
 vector<pair<int,G>> Js;
 while(in>>s){
  if(s!="FC"){getline(in,s);continue;}
  int e;in>>e;G A{};for(int x=0;x<j;x++)in>>A[x];
  if(C<0||e==C)Js.push_back({e,A});
 }
 vector<E> O;unsigned bit[7][7]{};
 for(int x=0;x<old;x++)for(int y=x+1;y<old;y++){bit[x][y]=bit[y][x]=1u<<O.size();O.emplace_back(x,y);}
 set<unsigned> S;
 while(cin>>s){
  if(s=="W"){int u,d,c;unsigned g;cin>>u>>d>>c>>g;S.insert(g);}
  getline(cin,s);
 }
 long tested=0,passed=0;
 set<unsigned>P;
 for(unsigned M:S)if(!P.count(M)){
  vector<int> p(old);iota(p.begin(),p.end(),0);
  do{
   unsigned B=0;for(unsigned x=M;x;x&=x-1){auto[u,v]=O[lo(x)];B|=bit[p[u]][p[v]];}
   P.insert(B);
  }while(next_permutation(p.begin(),p.end()));
  for(int ii=0;ii<int(Js.size());ii++){
   auto [c,A0]=Js[ii];G A{};
   vector<E> J,H;
   for(int u=0;u<j;u++)for(int v=u+1;v<j;v++)if(A0[u]>>v&1){edge(A,old+u,old+v);J.emplace_back(old+u,old+v);}
   for(unsigned x=M;x;x&=x-1){auto[u,v]=O[lo(x)];edge(A,u,v);}
   H=J;
   vector<unsigned> unused;
   auto match=[&](auto&&self,int k,int first,unsigned chosen)->void{
    if(k==q){unused.push_back(((1u<<j)-1)^chosen);return;}
    for(int z=first;z<int(J.size());z++){
     auto [u,v]=J[z];unsigned W=(1u<<(u-old))|(1u<<(v-old));
     if(!(chosen&W))self(self,k+1,z+1,chosen|W);
    }
   };
   match(match,0,0,0);sort(unused.begin(),unused.end());unused.erase(unique(unused.begin(),unused.end()),unused.end());
   auto extend=[&](auto&&self,G B,int u,int n,unsigned U)->bool{
    if(u==old){
     vector<vector<E>> clauses;
     for(int x=0;x<int(H.size());x++)for(int y=x+1;y<int(H.size());y++){
      auto[a,b]=H[x];auto[c,d]=H[y];
      if(a==c||a==d||b==c||b==d)continue;
      bool covers=false;
      vector<E> V;
      for(int e:{a,b})for(int f:{c,d}){
       if(B[e]>>f&1)covers=true;
       else if(e>=old||f>=old)V.emplace_back(e,f);
      }
      if(!covers)clauses.push_back(move(V));
     }
     auto go=[&](auto&&self2,G Y)->bool{
      vector<E> best;bool need=false;
      for(const auto& V:clauses){
       if(any_of(V.begin(),V.end(),[&](E p){return Y[p.first]>>p.second&1;}))continue;
       vector<E> now;
       for(auto[a,b]:V)if(able(Y,a,b,n))now.emplace_back(a,b);
       if(now.empty())return false;
       if(!need||now.size()<best.size()){best=move(now);need=true;if(best.size()==1)break;}
      }
      if(!need)return true;
      for(auto[a,b]:best){G Z=Y;edge(Z,a,b);if(self2(self2,Z))return true;}
      return false;
     };
     return go(go,B);
    }
    for(unsigned z=U;;z&=z-1){
     unsigned k=z&-z;
     int v=k?old+lo(k):n;
     if(able(B,u,v,n+int(!k))){
      G C=B;edge(C,u,v);H.emplace_back(u,v);
      if(self(self,C,u+1,n+int(!k),U^k))return true;
      H.pop_back();
     }
     if(!z)break;
    }
    return false;
   };
   bool ok=false;
   for(unsigned U:unused)if(extend(extend,A,0,old+j,U)){ok=true;break;}
   tested++;passed+=ok;
   if(ok)cout<<"W "<<M<<" "<<ii<<" "<<c<<endl;
  }
 }
 cout<<"total "<<tested<<" "<<passed<<endl;
}
