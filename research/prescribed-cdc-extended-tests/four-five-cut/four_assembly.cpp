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
 Mode identity{{1,0,0,0,1,0,0,0,1},{0,0,1,1,0}};
 auto x=find_if(M.begin(),M.end(),[&](const Mode&z){return z.R==identity.R&&z.C==identity.C;});
 if(x==M.end())abort();int id=x-M.begin();
 vector<Half>H,Z;
 auto add=[](vector<Half>&S, Half a){
  if(any_of(S.begin(),S.end(),[&](const Half&b){return covers(b,a);}))return;
  erase_if(S,[&](const Half&b){return covers(a,b);});
  S.push_back(a);
 };
 for(int i=0;i<M.size();i++)for(int j=0;j<M.size();j++){
  add(Z,half(i,j,id));
  for(int k=0;k<M.size();k++)add(H,half(i,j,k));
 }
 cout<<"Pareto half with/stationless final leg "<<H.size()<<" "<<Z.size()<<endl;
 int port[4][4]={{0,0,0,0},{0,0,1,1},{0,1,0,1},{0,1,1,0}};
 long long c1[16]={};
 for(auto a:Z)for(auto b:Z)for(auto e:M){
  bool robust=true;
  for(int sc=0;sc<3;sc++)for(int l=0;l<2;l++)for(int r=0;r<2;r++)
   if(a.C[2*sc+l]+b.C[2*sc+r]+cut(e,l,r,sc)<4)robust=false;
  if(!robust)continue;
  int profile=0;
  for(int i=0;i<4;i++){
   auto v=port[i];bool z=false;
   for(int p=0;p<3;p++)for(int q=0;q<3;q++)
    z|=bool(xor_[a.R[9*v[0]+3*v[1]+p]][b.R[9*v[2]+3*v[3]+q]]&e.R[3*p+q]);
   profile|=z<<i;
  }
  c1[profile]++;
 }
 cout<<"c1 connected robust Pareto profiles:";
 for(int j=0;j<16;j++)if(c1[j])cout<<" "<<j<<":"<<c1[j];
 cout<<endl;
 int branch[12][3]={{1,1,0},{2,0,1},{12,1,1},{13,1,2},{14,2,1},{15,2,2},{15,2,3},{15,3,2},{15,3,3},{15,3,4},{15,4,3},{15,4,4}};
 int perm[3][4]={{0,1,2,3},{0,2,1,3},{0,3,2,1}};
 long long c2[16]={};
 for(auto a:H)for(auto b:branch){
  if(a.C[0]+b[2]<4||a.C[2]+b[1]<4||a.C[4]+1<4)continue;
  int profile=0;
  for(int i=0;i<4;i++){
   auto v=port[i];int x=0;
   for(int r=0;r<4;r++)if(b[0]>>r&1)x|=1<<perm[v[3]][r];
   if(a.R[9*v[0]+3*v[1]+v[2]]&x)profile|=1<<i;
  }
  c2[profile]++;
 }
 cout<<"c2 3+1 robust Pareto profiles:";
 for(int j=0;j<16;j++)if(c2[j])cout<<" "<<j<<":"<<c2[j];
 cout<<endl;
 if(c1[0]||c2[0])return 1;
}
