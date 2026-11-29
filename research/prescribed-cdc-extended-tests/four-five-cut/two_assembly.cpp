#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
struct Mode {array<int,9> R;array<int,5>C;};
vector<Mode>M;
int xor_[16][16];
void init(){for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(a>>i&1 && b>>j&1)xor_[a][b]|=1<<(i^j);}
int min4(int x){return min(4,x);}
int cut(const Mode&m,int a,int b,int scenario){
 if(scenario==0)return m.C[1+2*a+b]; // mark A variable 1, B variable 0
 if(scenario==1)return m.C[1+2*(1-a)+(1-b)];
 return (!a&&!b?m.C[0]:int(a!=b)); // both marked groups on side1
}
array<int,3> col={0,1,2};
struct Half {
 array<int,27> R;array<int,6>C; int ids[3];
};
bool identical(const Half&a,const Half&b){return a.R==b.R&&a.C==b.C;}
bool covers(const Half&a,const Half&b){
 for(int j=0;j<27;j++)if(a.R[j]&~b.R[j])return false;
 for(int j=0;j<6;j++)if(a.C[j]<b.C[j])return false;
 return true;
}
Half half(int i,int j,int k){
 auto a=M[i],b=M[j],c=M[k];
 Half x{};x.ids[0]=i;x.ids[1]=j;x.ids[2]=k;
 for(int p=0;p<3;p++)for(int q=0;q<3;q++)for(int r=0;r<3;r++){
  int z=0;
  do{z|=xor_[xor_[a.R[3*p+col[0]]][b.R[3*q+col[1]]]][c.R[3*col[2]+r]];}while(next_permutation(col.begin(),col.end()));
  x.R[9*p+3*q+r]=z;
 }
 for(int s=0;s<3;s++)for(int m=0;m<2;m++)x.C[2*s+m]=min4(min(cut(a,0,0,s)+cut(b,0,0,s)+cut(c,0,m,s),cut(a,0,1,s)+cut(b,0,1,s)+cut(c,1,m,s)));
 return x;
}
int main(){
 init();
 int i;
 while(cin>>i){Mode m;for(auto&v:m.R)cin>>v;for(auto&v:m.C)cin>>v;M.push_back(m);}
 vector<Half>H;
 for(int i=0;i<M.size();i++)for(int j=0;j<M.size();j++)for(int k=0;k<M.size();k++){
  Half a=half(i,j,k);
  if(any_of(H.begin(),H.end(),[&](const Half&b){return covers(b,a);}))continue;
  erase_if(H,[&](const Half&b){return covers(a,b);});
  H.push_back(a);
 }
 cout<<"Pareto half states "<<H.size()<<endl;
 vector<pair<int,int>> I;for(int p=0;p<5;p++)for(int q=p+1;q<5;q++)I.emplace_back(p,q);
 auto e=[&](int p,int q){if(p>q)swap(p,q);return 1<<(find(I.begin(),I.end(),make_pair(p,q))-I.begin());};
 set<int>P,B,C;array<int,5> p={0,1,2,3,4};
 do{
  int a=0,b=0,c=0;
  for(int i=0;i<5;i++)a|=e(p[i],p[(i+1)%5]);
  for(auto [i,j]:vector<pair<int,int>>{{0,1},{0,2},{1,2},{0,3},{0,4},{3,4}})b|=e(p[i],p[j]);
  for(int i=0;i<4;i++)c|=e(p[i],p[(i+1)%4]);
  P.insert(a);B.insert(b);C.insert(c);
 }while(next_permutation(p.begin(),p.end()));
 long long robust=0,noC4=0,allowsP=0,allowsB=0;
 set<int>relation_class;
 for(const Half&a:H)for(const Half&b:H)for(int k=0;k<M.size();k++){
  auto c=M[k];bool valid=true;
  for(int s=0;s<3;s++)for(int m=0;m<2;m++)if(a.C[2*s+m]+b.C[2*s+m]+cut(c,0,m,s)<4)valid=false;
  if(!valid)continue;robust++;
  int rel=0,at=0;
  for(auto [i,j]:I){
   int v[5]={0,0,0,0,0};v[i]=1;v[j]=2;
   bool yes=false;
   do{
    int l=a.R[v[0]*9+v[1]*3+col[0]];
    int r=b.R[v[3]*9+v[4]*3+col[2]];
    if(xor_[l][r]&c.R[3*v[2]+col[1]])yes=true;
   }while(next_permutation(col.begin(),col.end()));
   if(yes)rel|=1<<at;
   at++;
  }
  relation_class.insert(rel);
  if(none_of(C.begin(),C.end(),[&](int c){return (rel&c)==c;}))noC4++;
  auto p=find_if(P.begin(),P.end(),[&](int p){return !(rel&~p);});
  auto q=find_if(B.begin(),B.end(),[&](int q){return !(rel&~q);});
  if(p!=P.end()||q!=B.end()){
   cout<<"HIT C5="<<(p!=P.end()?*p:-1)<<" bow="<<(q!=B.end()?*q:-1)<<" relation="<<rel<<" macro modes";
   for(int i:a.ids)cout<<" "<<i;cout<<" "<<k;for(int i:b.ids)cout<<" "<<i;cout<<endl;
   if(p!=P.end())allowsP++;
   if(q!=B.end())allowsB++;
  }
 }
 cout<<"robust "<<robust<<" distinct relations "<<relation_class.size()<<" noC4 "<<noC4<<" C5 "<<allowsP<<" bow "<<allowsB<<endl;
}
